#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Nutrixa Catalog Price Agent
===========================

Автономный агент ежедневного обновления каталога «Нутрикс» (Nutrixa):
  * актуализирует средние розничные цены продуктов в РФ (`avgPricePerKg`);
  * принимает новые продукты/рецепты из папки `incoming_recipes/`;
  * ведёт подробный журнал в `agent.log`;
  * при изменениях поднимает версию в `manifest.json` и делает git commit + push.

Работает на стандартной библиотеке Python 3.
`requests` и `beautifulsoup4` используются, если установлены (мягкая зависимость);
иначе автоматически включается безопасный фолбэк на `urllib`.

Примеры запуска:
    python price_agent.py --dry-run          # сухой прогон: 5 продуктов, без записи и без git
    python price_agent.py                    # полный прогон + commit + push
    python price_agent.py --offline          # без сети: только плавная индексация цен
    python price_agent.py --limit 20 --no-push
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import logging
import math
import os
import random
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

# --------------------------------------------------------------------------------------
# Пути и константы
# --------------------------------------------------------------------------------------

BASE_DIR = Path(__file__).resolve().parent
CATALOG_PATH = BASE_DIR / "nutrition_catalog.json"
MANIFEST_PATH = BASE_DIR / "manifest.json"
INCOMING_DIR = BASE_DIR / "incoming_recipes"
FAILED_DIR = INCOMING_DIR / "failed"
LOG_PATH = BASE_DIR / "agent.log"
STATE_PATH = BASE_DIR / "agent_state.json"

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"
)

REQUEST_TIMEOUT = 8.0          # секунд на один HTTP-запрос
SLEEP_BETWEEN_REQUESTS = 0.5   # пауза между сетевыми запросами
MAX_PRICE_JUMP = 0.15          # максимум ±15% за один запуск
MIN_PLAUSIBLE_PRICE = 5.0      # руб/кг — нижняя граница здравого смысла
MAX_PLAUSIBLE_PRICE = 20000.0  # руб/кг — верхняя граница здравого смысла
FALLBACK_DAILY_DRIFT = 0.00025  # 0.025% в сутки на продукт, если сеть недоступна
MAX_LOG_LINES = 400            # ограничение размера agent.log (строк)

log = logging.getLogger("nutrixa.agent")

# Мягкие зависимости: без них агент остаётся работоспособным.
try:  # pragma: no cover - зависит от окружения
    import requests  # type: ignore
except Exception:  # noqa: BLE001
    requests = None  # type: ignore[assignment]

try:  # pragma: no cover - зависит от окружения
    from bs4 import BeautifulSoup  # type: ignore
except Exception:  # noqa: BLE001
    BeautifulSoup = None  # type: ignore[assignment]


# --------------------------------------------------------------------------------------
# Логирование
# --------------------------------------------------------------------------------------

def setup_logging(verbose: bool = False) -> None:
    """Файловый (UTF-8) + консольный обработчики. Файл ротируется вручную."""
    try:  # длинный журнал не должен расти бесконечно
        if LOG_PATH.exists() and LOG_PATH.stat().st_size > 1_500_000:
            lines = LOG_PATH.read_text(encoding="utf-8", errors="replace").splitlines()
            LOG_PATH.write_text("\n".join(lines[-MAX_LOG_LINES:]) + "\n", encoding="utf-8")
    except OSError:
        pass

    log.setLevel(logging.DEBUG)
    log.handlers.clear()
    fmt = logging.Formatter("%(asctime)s | %(levelname)-7s | %(message)s", "%Y-%m-%d %H:%M:%S")

    file_handler = logging.FileHandler(LOG_PATH, encoding="utf-8")
    file_handler.setLevel(logging.DEBUG)
    file_handler.setFormatter(fmt)
    log.addHandler(file_handler)

    console = logging.StreamHandler(sys.stdout)
    console.setLevel(logging.DEBUG if verbose else logging.INFO)
    console.setFormatter(fmt)
    log.addHandler(console)

    # Кириллица в консоли Windows — не повод падать.
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")  # type: ignore[attr-defined]
    except Exception:  # noqa: BLE001
        pass


def log_separator(title: str) -> None:
    log.info("=" * 78)
    log.info(title)
    log.info("=" * 78)


# --------------------------------------------------------------------------------------
# Утилиты
# --------------------------------------------------------------------------------------

def utc_now_iso() -> str:
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def load_json(path: Path, default: Any = None) -> Any:
    if not path.exists():
        return default
    with path.open("r", encoding="utf-8") as fh:
        return json.load(fh)


def save_json(path: Path, data: Any) -> None:
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("w", encoding="utf-8", newline="\n") as fh:
        json.dump(data, fh, ensure_ascii=False, indent=2)
        fh.write("\n")
    os.replace(tmp, path)


def as_float(value: Any, default: Optional[float] = None) -> Optional[float]:
    if isinstance(value, bool):
        return default
    if isinstance(value, (int, float)):
        return float(value)
    if isinstance(value, str):
        cleaned = value.replace("\u00a0", "").replace(" ", "").replace(",", ".")
        try:
            return float(cleaned)
        except ValueError:
            return default
    return default


def median(values: Sequence[float]) -> float:
    ordered = sorted(values)
    n = len(ordered)
    if n == 0:
        raise ValueError("median() arg is an empty sequence")
    mid = n // 2
    return ordered[mid] if n % 2 else (ordered[mid - 1] + ordered[mid]) / 2.0


def slugify(name: str) -> str:
    translit = {
        "а": "a", "б": "b", "в": "v", "г": "g", "д": "d", "е": "e", "ё": "e",
        "ж": "zh", "з": "z", "и": "i", "й": "y", "к": "k", "л": "l", "м": "m",
        "н": "n", "о": "o", "п": "p", "р": "r", "с": "s", "т": "t", "у": "u",
        "ф": "f", "х": "h", "ц": "c", "ч": "ch", "ш": "sh", "щ": "sch", "ъ": "",
        "ы": "y", "ь": "", "э": "e", "ю": "yu", "я": "ya",
    }
    out = []
    for ch in name.lower():
        if ch in translit:
            out.append(translit[ch])
        elif ch.isalnum():
            out.append(ch)
        elif ch in " -_/":
            out.append("_")
    slug = re.sub(r"_+", "_", "".join(out)).strip("_")
    return slug or "item"


# --------------------------------------------------------------------------------------
# Сеть
# --------------------------------------------------------------------------------------

_HTTP_STATS = {"requests": 0}


def http_get(url: str, timeout: float = REQUEST_TIMEOUT) -> Optional[str]:
    """GET с браузерным User-Agent. Возвращает текст или None (никогда не бросает)."""
    _HTTP_STATS["requests"] += 1
    headers = {
        "User-Agent": USER_AGENT,
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "ru-RU,ru;q=0.9,en;q=0.7",
        "Cache-Control": "no-cache",
    }
    if requests is not None:
        try:
            resp = requests.get(url, headers=headers, timeout=timeout)
            if resp.status_code == 200:
                resp.encoding = resp.encoding or "utf-8"
                return resp.text
            log.debug("HTTP %s для %s", resp.status_code, url)
            return None
        except Exception as exc:  # noqa: BLE001
            log.debug("Ошибка requests (%s): %s", type(exc).__name__, url)
            return None

    # Фолбэк на стандартную библиотеку.
    import urllib.error
    import urllib.request

    req = urllib.request.Request(url, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:  # noqa: S310
            charset = resp.headers.get_content_charset() or "utf-8"
            return resp.read().decode(charset, errors="replace")
    except Exception as exc:  # noqa: BLE001
        log.debug("Ошибка urllib (%s): %s", type(exc).__name__, url)
        return None


def strip_tags(html: str) -> str:
    text = re.sub(r"(?is)<(script|style).*?</\1>", " ", html)
    text = re.sub(r"(?s)<[^>]+>", " ", text)
    text = (
        text.replace("&nbsp;", " ").replace("&amp;", "&").replace("&quot;", '"')
        .replace("&#39;", "'").replace("&lt;", "<").replace("&gt;", ">")
    )
    return re.sub(r"\s+", " ", text).strip()


# --------------------------------------------------------------------------------------
# Извлечение цены из текста
# --------------------------------------------------------------------------------------

_NUMBER = r"(\d{1,3}(?:[ \u00a0\u202f]\d{3})+|\d{1,5})(?:[.,](\d{1,2}))?"
PRICE_TOKEN = re.compile(_NUMBER + r"\s*(?:₽|руб(?:\.|лей|ля|ль)?|р\.)", re.IGNORECASE)
PER_KG_RE = re.compile(r"(?:за|/|в)\s*(?:1\s*)?(?:кг|килограмм\w*)", re.IGNORECASE)
PER_100G_RE = re.compile(r"(?:за|/|в)\s*(?:100\s*)?(?:г|гр|грамм\w*)\b", re.IGNORECASE)
PACK_RE = re.compile(r"(\d{2,4})\s*(?:г|гр|грамм\w*)\b", re.IGNORECASE)
PER_PIECE_RE = re.compile(r"(?:за|/)\s*(?:1\s*)?(?:шт|штук\w*)", re.IGNORECASE)


def _token_number(match: re.Match[str]) -> Optional[float]:
    integer = match.group(1).replace(" ", "").replace("\u00a0", "").replace("\u202f", "")
    fraction = match.group(2)
    try:
        return float(integer + ("." + fraction if fraction else ""))
    except ValueError:
        return None


def _unit_multiplier(window: str) -> Optional[float]:
    """Во сколько раз умножить цену, чтобы получить руб/кг. None — единица не распознана."""
    lowered = window.lower()
    if PER_100G_RE.search(lowered):
        return 10.0
    if PER_KG_RE.search(lowered):
        return 1.0
    if PER_PIECE_RE.search(lowered):
        return None
    if "упак" in lowered:
        pack = PACK_RE.search(lowered)
        if pack:
            weight = as_float(pack.group(1))
            if weight and 20 <= weight <= 5000:
                return 1000.0 / weight
    return None


def extract_price_per_kg(text: str) -> Optional[float]:
    """Ищет в сниппете цену и нормализует её к рублям за килограмм."""
    if not text:
        return None
    text = strip_tags(text)
    candidates: List[float] = []
    for match in PRICE_TOKEN.finditer(text):
        window = text[max(0, match.start() - 70): match.end() + 70]
        multiplier = _unit_multiplier(window)
        if multiplier is None:
            continue
        number = _token_number(match)
        if number is None:
            continue
        per_kg = number * multiplier
        if MIN_PLAUSIBLE_PRICE <= per_kg <= MAX_PLAUSIBLE_PRICE:
            candidates.append(per_kg)
    if not candidates:
        return None
    # Отбрасываем выбросы: оставляем значения в 3 раза от медианы.
    med = median(candidates)
    filtered = [c for c in candidates if med / 3.0 <= c <= med * 3.0]
    return round(median(filtered), 2)


def api_search(query: str) -> List[str]:
    """
    Опциональный внешний источник цен: если задана переменная окружения
    NUTRIXA_PRICE_API (шаблон URL с {query}), ответ используется как сниппет.
    Пример: NUTRIXA_PRICE_API=https://price.example/api/search?q={query}
    """
    template = os.environ.get("NUTRIXA_PRICE_API")
    if not template:
        return []
    url = template.replace("{query}", _urlencode(query))
    payload = http_get(url)
    if not payload:
        return []
    return [payload[:20000]]


def ddg_search(query: str) -> List[str]:
    url = "https://html.duckduckgo.com/html/?q=" + _urlencode(query) + "&kl=ru-ru"
    html = http_get(url)
    if not html:
        return []
    snippets: List[str] = []
    if BeautifulSoup is not None:
        try:
            soup = BeautifulSoup(html, "html.parser")
            for node in soup.select(".result__snippet, .result__body"):
                text = node.get_text(" ", strip=True)
                if text:
                    snippets.append(text)
            if snippets:
                return snippets[:10]
        except Exception as exc:  # noqa: BLE001
            log.debug("bs4/DDG: %s", exc)
    for raw in re.findall(r'(?is)class="result__snippet"[^>]*>(.*?)</(?:a|div|td)>', html):
        text = strip_tags(raw)
        if text:
            snippets.append(text)
    return snippets[:10]


def bing_search(query: str) -> List[str]:
    url = "https://www.bing.com/search?q=" + _urlencode(query) + "&cc=RU&setlang=ru"
    html = http_get(url)
    if not html:
        return []
    snippets: List[str] = []
    if BeautifulSoup is not None:
        try:
            soup = BeautifulSoup(html, "html.parser")
            for node in soup.select("li.b_algo"):
                text = node.get_text(" ", strip=True)
                if text:
                    snippets.append(text)
            if snippets:
                return snippets[:10]
        except Exception as exc:  # noqa: BLE001
            log.debug("bs4/Bing: %s", exc)
    for raw in re.findall(r'(?is)<li class="b_algo".*?</li>', html):
        text = strip_tags(raw)
        if text:
            snippets.append(text)
    return snippets[:10]


def _urlencode(text: str) -> str:
    from urllib.parse import quote_plus

    return quote_plus(text)


class PriceResolver:
    """Опрашивает открытые поисковые сниппеты и достаёт из них цену за кг."""

    def __init__(self, offline: bool = False, timeout: float = REQUEST_TIMEOUT) -> None:
        self.offline = offline
        self.timeout = timeout
        self._http_start = _HTTP_STATS["requests"]
        self.network_hits = 0
        self.network_misses = 0

    @property
    def requests_made(self) -> int:
        return _HTTP_STATS["requests"] - self._http_start

    def resolve(self, ingredient: Dict[str, Any]) -> Tuple[Optional[float], str]:
        if self.offline:
            return None, "offline"

        name = str(ingredient.get("name") or ingredient.get("id") or "").strip()
        if not name:
            return None, "нет названия"

        queries = [
            f'{name} цена за кг руб',
            f'{name} купить цена руб/кг',
        ]
        tried = 0
        for query in queries:
            tried += 1
            snippets = self._search(query)
            prices = [p for p in (extract_price_per_kg(s) for s in snippets) if p]
            # Если по названию нашлись разные веса — медиана устойчивее среднего.
            if prices:
                self.network_hits += 1
                source = f"web({len(prices)} цен, запрос {tried})"
                log.debug("Найдено %s для «%s»: %s", prices, name, source)
                return round(median(prices), 2), source
            time.sleep(SLEEP_BETWEEN_REQUESTS)

        self.network_misses += 1
        return None, "нет цены в сниппетах"

    def _search(self, query: str) -> List[str]:
        for provider in (api_search, ddg_search, bing_search):
            try:
                snippets = provider(query)
            except Exception as exc:  # noqa: BLE001
                log.debug("%s упал: %s", provider.__name__, exc)
                snippets = []
            if snippets:
                return snippets
            time.sleep(SLEEP_BETWEEN_REQUESTS)
        return []


# --------------------------------------------------------------------------------------
# Каталог
# --------------------------------------------------------------------------------------

def load_catalog() -> Dict[str, Any]:
    data = load_json(CATALOG_PATH)
    if not isinstance(data, dict):
        raise SystemExit(f"Не найден или повреждён {CATALOG_PATH.name}")
    data.setdefault("ingredients", [])
    data.setdefault("dishes", [])
    if not isinstance(data["ingredients"], list) or not isinstance(data["dishes"], list):
        raise SystemExit("В каталоге поля ingredients/dishes должны быть массивами")
    return data


def load_manifest() -> Dict[str, Any]:
    data = load_json(MANIFEST_PATH, default={}) or {}
    data.setdefault("version", 0)
    data.setdefault("ingredientsCount", 0)
    data.setdefault("dishesCount", 0)
    return data


def sanitize_price(value: Any) -> Optional[float]:
    price = as_float(value)
    if price is None or not math.isfinite(price):
        return None
    if not (MIN_PLAUSIBLE_PRICE <= price <= MAX_PLAUSIBLE_PRICE):
        return None
    return round(price, 2)


def clamp_price(old: float, new: float) -> Tuple[float, bool]:
    """Защита от аномалий: не более ±15% за один запуск."""
    if old <= 0:
        return new, False
    low, high = old * (1.0 - MAX_PRICE_JUMP), old * (1.0 + MAX_PRICE_JUMP)
    if new < low:
        return round(low, 2), True
    if new > high:
        return round(high, 2), True
    return round(new, 2), False


def load_state() -> Dict[str, Any]:
    state = load_json(STATE_PATH, default={}) or {}
    state.setdefault("indexedOn", {})
    return state


def fallback_index_price(ingredient: Dict[str, Any], state: Dict[str, Any], today: str) -> Tuple[Optional[float], str]:
    """
    Плавная микро-индексация, когда сеть недоступна.
    Применяется не чаще одного раза в сутки на продукт и не более 0.025%,
    поэтому данные не «разъезжаются», а редкие продукты остаются правдоподобными.
    """
    item_id = str(ingredient.get("id") or "")
    old_price = as_float(ingredient.get("avgPricePerKg"))
    if not item_id or old_price is None:
        return None, "нет исходной цены"

    indexed_on = state.setdefault("indexedOn", {})
    if indexed_on.get(item_id) == today:
        return None, "микро-индексация уже применена сегодня"

    rng = random.Random(f"{item_id}:{today}")
    drift = FALLBACK_DAILY_DRIFT * rng.uniform(0.2, 1.8)
    new_price = round(old_price * (1.0 + drift), 2)
    indexed_on[item_id] = today
    return new_price, f"индексация +{drift * 100:.3f}%"


# --------------------------------------------------------------------------------------
# incoming_recipes
# --------------------------------------------------------------------------------------

INGREDIENT_NUM_FIELDS = (
    "avgPricePerKg", "calories", "protein", "fat", "carbs", "fiber", "water",
    "saturatedFat", "monounsaturatedFat", "polyunsaturatedFat", "omega3", "omega6",
    "transFat", "cholesterolMg", "vitAMcg", "vitB1Mg", "vitB2Mg", "vitB3Mg",
    "vitB5Mg", "vitB6Mg", "vitB9Mcg", "vitB12Mcg", "vitCMg", "vitDMcg", "vitEMg",
    "vitKMcg", "potassiumMg", "calciumMg", "magnesiumMg", "sodiumMg",
    "phosphorusMg", "ironMg", "zincMg", "iodineMcg", "seleniumMcg",
)


def _looks_like_dish(item: Dict[str, Any]) -> bool:
    """Блюдо — объект со списком компонентов вида {ingredientId, grams}."""
    components = item.get("ingredients")
    if not isinstance(components, list) or not components:
        return False
    if "calories" in item or "avgPricePerKg" in item:
        return False
    return all(
        isinstance(comp, dict) and ("ingredientId" in comp or "grams" in comp)
        for comp in components
    )


def _looks_like_ingredient(item: Dict[str, Any]) -> bool:
    if not str(item.get("name") or "").strip():
        return False
    return any(key in item for key in ("avgPricePerKg", "calories", "protein"))


def normalize_ingredient(raw: Dict[str, Any]) -> Tuple[Optional[Dict[str, Any]], List[str]]:
    warnings: List[str] = []
    name = str(raw.get("name") or "").strip()
    item_id = str(raw.get("id") or "").strip()
    if not name:
        return None, ["у продукта отсутствует name"]
    if not item_id:
        item_id = slugify(name)
        warnings.append(f"id сгенерирован: {item_id}")

    price = sanitize_price(raw.get("avgPricePerKg"))
    if price is None:
        warnings.append("avgPricePerKg отсутствует или неправдоподобен — пропуск")
        return None, warnings

    item: Dict[str, Any] = {"id": item_id, "name": name}
    if raw.get("category"):
        item["category"] = str(raw["category"]).strip()
    item["avgPricePerKg"] = price
    for field in INGREDIENT_NUM_FIELDS[1:]:
        value = as_float(raw.get(field), 0.0)
        item[field] = round(value if value is not None else 0.0, 4)
    return item, warnings


def normalize_dish(raw: Dict[str, Any], known_ingredients: set) -> Tuple[Optional[Dict[str, Any]], List[str]]:
    warnings: List[str] = []
    name = str(raw.get("name") or "").strip()
    components = raw.get("ingredients")
    if not name:
        return None, ["у блюда отсутствует name"]
    if not isinstance(components, list) or not components:
        return None, ["у блюда отсутствует непустой список ingredients"]

    parts: List[Dict[str, Any]] = []
    for comp in components:
        if not isinstance(comp, dict):
            warnings.append("пропущен некорректный компонент блюда")
            continue
        ing_id = str(comp.get("ingredientId") or comp.get("id") or "").strip()
        grams = as_float(comp.get("grams"))
        if not ing_id or grams is None or grams <= 0:
            warnings.append("пропущен компонент без ingredientId/grams")
            continue
        if known_ingredients and ing_id not in known_ingredients:
            warnings.append(f"компонент «{ing_id}» отсутствует в каталоге продуктов")
        parts.append({"ingredientId": ing_id, "grams": round(float(grams), 1)})

    if not parts:
        return None, warnings + ["у блюда нет валидных компонентов"]

    item_id = str(raw.get("id") or "").strip() or slugify(name)
    min_scale = as_float(raw.get("minScale"), 0.7) or 0.7
    max_scale = as_float(raw.get("maxScale"), 2.0) or 2.0
    if max_scale < min_scale:
        min_scale, max_scale = 0.7, 2.0
        warnings.append("minScale/maxScale были некорректны — заменены на 0.7/2.0")

    dish: Dict[str, Any] = {
        "id": item_id,
        "name": name,
        "recipeSteps": str(raw.get("recipeSteps") or "").strip(),
        "mealTypes": str(raw.get("mealTypes") or "LUNCH").strip(),
        "dietTags": str(raw.get("dietTags") or "").strip(),
        "subTags": str(raw.get("subTags") or "").strip(),
        "minScale": round(float(min_scale), 2),
        "maxScale": round(float(max_scale), 2),
        "ingredients": parts,
    }
    return dish, warnings


def split_incoming(payload: Any) -> Tuple[List[Dict[str, Any]], List[Dict[str, Any]], List[str]]:
    errors: List[str] = []
    ingredients: List[Dict[str, Any]] = []
    dishes: List[Dict[str, Any]] = []

    if isinstance(payload, list):
        raw_ingredients = [x for x in payload if isinstance(x, dict) and not _looks_like_dish(x)]
        raw_dishes = [x for x in payload if isinstance(x, dict) and _looks_like_dish(x)]
    elif isinstance(payload, dict):
        components = payload.get("ingredients")
        if _looks_like_dish(payload):
            raw_ingredients, raw_dishes = [], [payload]
        elif isinstance(components, list) and (
            "dishes" in payload or any(_looks_like_ingredient(x) for x in components if isinstance(x, dict))
        ):
            raw_ingredients = [x for x in components if isinstance(x, dict)]
            raw_dishes = payload.get("dishes") or []
            if not isinstance(raw_dishes, list):
                errors.append("поле dishes должно быть массивом")
                raw_dishes = []
        elif _looks_like_ingredient(payload):
            raw_ingredients, raw_dishes = [payload], []
        elif isinstance(components, list):
            raw_ingredients, raw_dishes = [], [payload]
        else:
            errors.append("не удалось определить тип объекта — нет name/ingredients")
            return ingredients, dishes, errors
    else:
        errors.append("корень JSON должен быть объектом или массивом")
        return ingredients, dishes, errors

    for raw in raw_ingredients:
        if isinstance(raw, dict):
            ingredients.append(raw)
        else:
            errors.append("элемент ingredients не является объектом")
    for raw in raw_dishes:
        if isinstance(raw, dict):
            dishes.append(raw)
        else:
            errors.append("элемент dishes не является объектом")
    return ingredients, dishes, errors


def merge_incoming(catalog: Dict[str, Any], dry_run: bool = False) -> Dict[str, Any]:
    report = {"files": 0, "ingredients_added": 0, "dishes_added": 0, "skipped": 0, "failed": 0, "pending": []}
    if not INCOMING_DIR.exists():
        return report

    files = sorted(p for p in INCOMING_DIR.iterdir() if p.is_file() and p.suffix.lower() == ".json")
    report["files"] = len(files)
    if not files:
        return report

    existing_ingredients = {str(i.get("id")): i for i in catalog["ingredients"] if isinstance(i, dict)}
    existing_dishes = {str(d.get("id")): d for d in catalog["dishes"] if isinstance(d, dict)}
    known_ids = set(existing_ingredients)

    for path in files:
        if dry_run:
            report["pending"].append(path.name)
            log.info("[dry-run] найден входящий файл %s — будет обработан при обычном запуске", path.name)
            continue
        try:
            payload = json.loads(path.read_text(encoding="utf-8"))
        except Exception as exc:  # noqa: BLE001
            report["failed"] += 1
            log.error("Не удалось прочитать %s: %s — файл перемещён в failed/", path.name, exc)
            _quarantine(path)
            continue

        raw_ingredients, raw_dishes, errors = split_incoming(payload)
        for err in errors:
            log.warning("%s: %s", path.name, err)
        if not raw_ingredients and not raw_dishes:
            report["failed"] += 1
            log.error("%s: не найдено ни продуктов, ни блюд — файл перемещён в failed/", path.name)
            _quarantine(path)
            continue

        added_ingredients: List[str] = []
        skipped: List[str] = []
        for raw in raw_ingredients:
            item, warnings = normalize_ingredient(raw)
            label = str(raw.get("name") or raw.get("id") or "без названия")
            for warning in warnings:
                log.warning("%s: «%s»: %s", path.name, label, warning)
            if item is None:
                report["skipped"] += 1
                continue
            if item["id"] in existing_ingredients:
                _fill_missing_fields(existing_ingredients[item["id"]], item)
                skipped.append(item["id"])
                report["skipped"] += 1
                continue
            existing_ingredients[item["id"]] = item
            known_ids.add(item["id"])
            catalog["ingredients"].append(item)
            added_ingredients.append(item["id"])
            report["ingredients_added"] += 1

        added_dishes: List[str] = []
        for raw in raw_dishes:
            item, warnings = normalize_dish(raw, known_ids)
            label = str(raw.get("name") or raw.get("id") or "без названия")
            for warning in warnings:
                log.warning("%s: «%s»: %s", path.name, label, warning)
            if item is None:
                report["skipped"] += 1
                continue
            if item["id"] in existing_dishes:
                skipped.append(item["id"])
                report["skipped"] += 1
                continue
            existing_dishes[item["id"]] = item
            catalog["dishes"].append(item)
            added_dishes.append(item["id"])
            report["dishes_added"] += 1

        if added_ingredients:
            log.info("%s: добавлены продукты: %s", path.name, ", ".join(added_ingredients))
        if added_dishes:
            log.info("%s: добавлены блюда: %s", path.name, ", ".join(added_dishes))
        if skipped:
            log.info("%s: дубликаты пропущены: %s", path.name, ", ".join(sorted(set(skipped))))
        log.info("%s: обработан и удалён из incoming_recipes/", path.name)
        try:
            path.unlink()
        except OSError as exc:
            log.error("Не удалось удалить %s: %s", path.name, exc)

    return report


def _fill_missing_fields(target: Dict[str, Any], source: Dict[str, Any]) -> None:
    """Дубликат не перезаписываем, но дозаполняем пустые поля."""
    for key, value in source.items():
        if key in ("id", "avgPricePerKg"):
            continue
        if key not in target or target[key] in (None, "", 0, 0.0):
            target[key] = value


def _quarantine(path: Path) -> None:
    try:
        FAILED_DIR.mkdir(parents=True, exist_ok=True)
        target = FAILED_DIR / f"{dt.datetime.now():%Y%m%d_%H%M%S}_{path.name}"
        path.replace(target)
    except OSError as exc:
        log.debug("Не удалось переместить %s: %s", path, exc)


# --------------------------------------------------------------------------------------
# Обновление цен
# --------------------------------------------------------------------------------------

def update_prices(
    catalog: Dict[str, Any],
    resolver: PriceResolver,
    state: Dict[str, Any],
    limit: Optional[int] = None,
    index_fallback: bool = True,
    dry_run: bool = False,
) -> Dict[str, Any]:
    ingredients: List[Dict[str, Any]] = [i for i in catalog["ingredients"] if isinstance(i, dict)]
    targets = ingredients[:limit] if limit else ingredients
    today = dt.date.today().isoformat()

    stats: Dict[str, Any] = {
        "checked": 0,
        "updated": 0,
        "clamped": 0,
        "indexed": 0,
        "kept": 0,
        "changes": [],
    }

    total = len(targets)
    for position, ingredient in enumerate(targets, start=1):
        name = str(ingredient.get("name") or ingredient.get("id") or "?")
        old_price = as_float(ingredient.get("avgPricePerKg"))
        stats["checked"] += 1
        if old_price is None:
            log.warning("[%d/%d] «%s»: нет исходной цены — пропуск", position, total, name)
            stats["kept"] += 1
            continue

        new_price, source = resolver.resolve(ingredient)
        clamped = False
        if new_price is None:
            if index_fallback:
                new_price, source = fallback_index_price(ingredient, state, today)
            if new_price is None:
                stats["kept"] += 1
                log.info("[%d/%d] %s: %s — цена оставлена %.2f ₽/кг", position, total, name, source, old_price)
                continue
        else:
            new_price, clamped = clamp_price(old_price, new_price)

        new_price = sanitize_price(new_price)
        if new_price is None:
            stats["kept"] += 1
            log.info("[%d/%d] %s: кандидат вне разумных границ — цена оставлена %.2f ₽/кг", position, total, name, old_price)
            continue

        if abs(new_price - old_price) < 0.01:
            stats["kept"] += 1
            log.debug("[%d/%d] %s: без изменений (%.2f ₽/кг)", position, total, name, old_price)
            continue

        if clamped:
            stats["clamped"] += 1
            log.warning(
                "[%d/%d] %s: аномальный кандидат ограничен до ±%.0f%%: %.2f → %.2f ₽/кг (%s)",
                position, total, name, MAX_PRICE_JUMP * 100, old_price, new_price, source,
            )
        else:
            log.info(
                "[%d/%d] %s: %.2f → %.2f ₽/кг (%+.2f%%, %s)",
                position, total, name, old_price, new_price,
                (new_price - old_price) / old_price * 100.0, source,
            )

        if not dry_run:
            ingredient["avgPricePerKg"] = new_price
        stats["updated"] += 1
        if source.startswith("индексация"):
            stats["indexed"] += 1
        stats["changes"].append({
            "id": ingredient.get("id"),
            "name": name,
            "old": old_price,
            "new": new_price,
            "source": source,
        })

    return stats


# --------------------------------------------------------------------------------------
# Manifest и git
# --------------------------------------------------------------------------------------

def build_manifest(manifest: Dict[str, Any], catalog: Dict[str, Any], bump: bool) -> Dict[str, Any]:
    updated = dict(manifest)
    if bump:
        updated["version"] = int(manifest.get("version") or 0) + 1
        updated["updatedAt"] = utc_now_iso()
    updated["ingredientsCount"] = len(catalog["ingredients"])
    updated["dishesCount"] = len(catalog["dishes"])
    if "catalogUrl" not in updated:
        updated["catalogUrl"] = "https://raw.githubusercontent.com/v0v4ik0/nutrixa-catalog/main/nutrition_catalog.json"
    return updated


def run_git(args: Sequence[str]) -> Tuple[int, str]:
    try:
        result = subprocess.run(
            ["git", *args],
            cwd=str(BASE_DIR),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=120,
        )
        output = (result.stdout or "").strip() + ("\n" + result.stderr.strip() if result.stderr.strip() else "")
        return result.returncode, output.strip()
    except FileNotFoundError:
        return 127, "git не найден в PATH"
    except subprocess.TimeoutExpired:
        return 124, "git: превышено время ожидания"
    except Exception as exc:  # noqa: BLE001
        return 1, f"git: {type(exc).__name__}: {exc}"


def current_branch(default: str = "main") -> str:
    code, out = run_git(["rev-parse", "--abbrev-ref", "HEAD"])
    name = out.strip().splitlines()[0] if code == 0 and out.strip() else ""
    return name if name and name != "HEAD" else default


def commit_and_push(version: int, push: bool = True) -> bool:
    log.info("Публикация каталога: git add / commit / push")
    code, out = run_git(["add", "nutrition_catalog.json", "manifest.json"])
    if code != 0:
        log.error("git add завершился с ошибкой: %s", out)
        return False

    code, out = run_git(["diff", "--cached", "--quiet"])
    if code == 0:
        log.info("Нет изменений в индексе git — commit не требуется")
        return False

    code, out = run_git(["commit", "-m", f"Auto update catalog v{version}"])
    if code != 0:
        log.error("git commit завершился с ошибкой: %s", out)
        return False
    log.info("Коммит создан: %s", out.splitlines()[0] if out else f"Auto update catalog v{version}")

    if not push:
        log.info("git push пропущен (--no-push)")
        return True

    code, out = run_git(["push", "origin", current_branch()])
    if code != 0:
        log.error("git push завершился с ошибкой: %s", out)
        return False
    log.info("git push выполнен успешно")
    return True


# --------------------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------------------

def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Агент обновления каталога Nutrixa: цены, новые рецепты, manifest, git.",
    )
    parser.add_argument("--dry-run", action="store_true", help="проверить 5 продуктов, ничего не записывать и не пушить")
    parser.add_argument("--limit", type=int, default=None, help="обработать только первые N продуктов")
    parser.add_argument("--offline", action="store_true", help="не ходить в сеть, только плавная индексация цен")
    parser.add_argument("--no-index", action="store_true", help="отключить микро-индексацию при недоступности сети")
    parser.add_argument("--no-push", action="store_true", help="сделать commit, но не выполнять git push")
    parser.add_argument("--no-git", action="store_true", help="не трогать git вообще")
    parser.add_argument("--verbose", action="store_true", help="подробный вывод в консоль")
    return parser.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = parse_args(argv)
    dry_run: bool = bool(args.dry_run)
    limit = args.limit if args.limit is not None else (5 if dry_run else None)

    setup_logging(args.verbose)
    log_separator(f"Nutrixa price agent | dry-run={dry_run} | limit={limit or 'all'} | offline={args.offline}")

    catalog = load_catalog()
    manifest = load_manifest()
    state = load_state()

    log.info(
        "Каталог: %d продуктов, %d блюд; manifest v%s",
        len(catalog["ingredients"]), len(catalog["dishes"]), manifest.get("version"),
    )
    if requests is None:
        log.warning("Модуль requests не найден — используется стандартный urllib")
    if BeautifulSoup is None:
        log.warning("Модуль bs4 не найден — HTML разбирается регулярными выражениями")

    # 1. Новые продукты и рецепты из incoming_recipes/
    log.info("Проверка папки incoming_recipes/ …")
    incoming = merge_incoming(catalog, dry_run=dry_run)
    if incoming["files"] == 0:
        log.info("incoming_recipes/ пуста — нечего импортировать")
    elif not dry_run:
        log.info(
            "Импорт: файлов %d, новых продуктов %d, новых блюд %d, пропущено %d, ошибок %d",
            incoming["files"], incoming["ingredients_added"], incoming["dishes_added"],
            incoming["skipped"], incoming["failed"],
        )

    # 2. Цены
    log.info("Обновление цен (продуктов к проверке: %d) …", len(catalog["ingredients"]) if limit is None else min(limit, len(catalog["ingredients"])))
    resolver = PriceResolver(offline=args.offline)
    stats = update_prices(
        catalog,
        resolver,
        state,
        limit=limit,
        index_fallback=not args.no_index,
        dry_run=dry_run,
    )

    log_separator(
        "Итог: проверено %d, изменено %d (из них ограничено ±15%%: %d, индексация: %d), без изменений %d"
        % (stats["checked"], stats["updated"], stats["clamped"], stats["indexed"], stats["kept"])
    )
    log.info("Сетевых запросов: %d, попаданий: %d, промахов: %d",
             resolver.requests_made, resolver.network_hits, resolver.network_misses)
    if resolver.requests_made and not resolver.network_hits and not resolver.offline:
        log.warning(
            "Сетевые источники не вернули ни одной цены (блокировка/нет доступа) — "
            "применена плавная индексация, данные каталога не повреждены"
        )

    catalog_changed = bool(stats["updated"] or incoming["ingredients_added"] or incoming["dishes_added"])
    counts_changed = (
        len(catalog["ingredients"]) != int(manifest.get("ingredientsCount") or 0)
        or len(catalog["dishes"]) != int(manifest.get("dishesCount") or 0)
    )

    if dry_run:
        for change in stats["changes"]:
            log.info("[dry-run] изменилось бы: %s — %.2f → %.2f ₽/кг (%s)",
                     change["name"], change["old"], change["new"], change["source"])
        log.info("[dry-run] файлы не записаны, git не тронут, manifest не изменён")
        return 0

    if not catalog_changed and not counts_changed:
        log.info("Изменений нет — manifest и git не требуются")
        save_json(STATE_PATH, state)
        return 0

    # 3. Сохранение каталога и manifest
    save_json(CATALOG_PATH, catalog)
    new_manifest = build_manifest(manifest, catalog, bump=True)
    save_json(MANIFEST_PATH, new_manifest)
    save_json(STATE_PATH, state)
    log.info(
        "manifest обновлён: v%s → v%s, продуктов %d, блюд %d, updatedAt %s",
        manifest.get("version"), new_manifest["version"],
        new_manifest["ingredientsCount"], new_manifest["dishesCount"], new_manifest["updatedAt"],
    )

    # 4. Git
    if args.no_git:
        log.info("git пропущен (--no-git)")
        return 0
    ok = commit_and_push(int(new_manifest["version"]), push=not args.no_push)
    if not ok:
        log.warning("Публикация не завершена — данные сохранены локально, повторный запуск дозапушит изменения")
        return 1
    log.info("Готово: каталог v%s опубликован", new_manifest["version"])
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        log.warning("Прервано пользователем")
        sys.exit(130)
    except SystemExit:
        raise
    except Exception as exc:  # noqa: BLE001
        logging.getLogger("nutrixa.agent").exception("Непредвиденная ошибка: %s", exc)
        sys.exit(1)
