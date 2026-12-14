#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Nutrixa Catalog Price Agent
===========================

Автономный агент ежедневного обновления каталога «Нутрикс» (Nutrixa):
  * актуализирует средние розничные цены продуктов в РФ (`avgPricePerKg`);
  * обрабатывает пачками по 65 продуктов в день (ротация по кругу за ~7 дней);
  * принимает новые продукты/рецепты из папки `incoming_recipes/`;
  * ведёт подробный журнал в `agent.log`;
  * при изменениях поднимает версию в `manifest.json` и делает git commit + push.

Источники цен (по порядку, до первого успеха):
  1. Росстат — официальные средние потребительские цены РФ (xlsx, кэш 7 дней);
  2. масс-маркет каталоги Metro / Ашан (SSR/JSON, коэффициент 0.95);
  3. Vkusvill — открытый каталог, нижний квартиль × 0.75 (поправка масс-маркета);
  4. Ценомер — https://tsenomer.ru/produkti/<продукт>/ (открытый мониторинг цен РФ);
  5. поисковая выдача Яндекса / Mail.ru (браузерные заголовки, обработка редиректов);
  6. опциональный свой источник через переменную окружения NUTRIXA_PRICE_API;
  7. если ни один источник не дал цену — текущая цена сохраняется без изменений
     (плавная микро-индексация включается только при полной недоступности сети).

Работает на стандартной библиотеке Python 3.
`requests` и `beautifulsoup4` используются, если установлены (мягкая зависимость);
иначе автоматически включается безопасный фолбэк на `urllib` и регулярные выражения.

Примеры запуска:
    python price_agent.py --dry-run                      # сухой прогон 5 продуктов, без записи и git
    python price_agent.py --dry-run --only "Куриная грудка,Гречка,Молоко,Яйцо куриное,Картофель"
    python price_agent.py                                # пачка 65 продуктов + commit + push
    python price_agent.py --batch-size 20 --workers 4
"""

from __future__ import annotations

import argparse
import collections
import datetime as dt
import io
import json
import logging
import math
import os
import random
import re
import subprocess
import sys
import threading
import time
import xml.etree.ElementTree as ET
import zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple
from urllib.parse import quote_plus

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
ROSSTAT_CACHE_PATH = BASE_DIR / "rosstat_cache.json"

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"
)

DEFAULT_BATCH_SIZE = 65        # сколько продуктов проверять за один запуск
DEFAULT_WORKERS = 6            # параллельных запросов (ускоряет дневной прогон)
REQUEST_TIMEOUT = 20.0         # секунд на один HTTP-запрос
SLEEP_BETWEEN_REQUESTS = 0.5   # пауза между сетевыми запросами (в каждом потоке)
MAX_PRICE_JUMP = 0.15          # максимум ±15% за один запуск
VKUSVILL_MARKET_FACTOR = 0.75  # Vkusvill на 25-35% дороже масс-маркета → поправка
MAX_GROWTH_FROM_INITIAL = 0.35  # потолок роста к стартовой цене из agent_state.json
MIN_PLAUSIBLE_PRICE = 5.0      # руб/кг — нижняя граница здравого смысла
MAX_PLAUSIBLE_PRICE = 20000.0  # руб/кг — верхняя граница здравого смысла
FALLBACK_DAILY_DRIFT = 0.00025  # 0.025% в сутки на продукт, если сеть недоступна
MAX_LOG_LINES = 400            # ограничение размера agent.log (строк)

TSENOMER_BASE = "https://tsenomer.ru"
VKUSVILL_SEARCH = "https://vkusvill.ru/search/?q={query}"

ROSSTAT_PAGE = "https://rosstat.gov.ru/statistics/price"
ROSSTAT_TTL_DAYS = 7
ROSSTAT_EGG_PACK_KG = 0.58  # десяток яиц ≈ 0.58 кг

# Каталоги масс-маркета: (название, шаблон поиска, коэффициент к средней цене).
MASS_MARKET_SITES = (
    ("Metro", "https://online.metro-cc.ru/search?q={query}", 0.95),
    ("Ашан", "https://www.auchan.ru/search/?q={query}", 0.95),
)

# Вес одного яйца по категории (граммы) — для пересчёта «цена за десяток» → «цена за кг».
EGG_WEIGHT_G = {"с0": 65.0, "с1": 55.0, "с2": 45.0, "с3": 35.0, "отборн": 70.0, "экстра": 60.0}
DEFAULT_EGG_WEIGHT_G = 55.0
DEFAULT_EGGS_PER_PACK = 10

# Явные слаги Ценомерa для частых продуктов (остальные — транслитерацией названия).
TSENOMER_SLUGS = {
    "молоко": "moloko",
    "молоко 2,5%": "moloko",
    "молоко 3,2%": "moloko",
    "яйцо": "yaitso",
    "яйцо куриное": "yaitso",
    "гречка": "grechka",
    "картофель": "kartofel",
}

log = logging.getLogger("nutrixa.agent")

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
    """Файловый (UTF-8) + консольный обработчики. Файл подрезается при разрастании."""
    try:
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


def lower_quartile(values: Sequence[float]) -> float:
    """
    Нижний квартиль (25%). В розничном каталоге он ближе к базовому ассортименту,
    чем медиана, которую завышают премиальные бренды и мелкая фасовка.
    """
    ordered = sorted(values)
    if not ordered:
        raise ValueError("lower_quartile() arg is an empty sequence")
    if len(ordered) == 1:
        return ordered[0]
    position = 0.25 * (len(ordered) - 1)
    lower = int(math.floor(position))
    upper = int(math.ceil(position))
    if lower == upper:
        return ordered[lower]
    return ordered[lower] + (ordered[upper] - ordered[lower]) * (position - lower)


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
    return re.sub(r"_+", "_", "".join(out)).strip("_") or "item"


# --------------------------------------------------------------------------------------
# Сеть
# --------------------------------------------------------------------------------------

_HTTP_STATS = {"requests": 0}
_HTTP_LOCK = threading.Lock()


class HttpClient:
    """Потокобезопасный GET с браузерными заголовками и сессией на поток."""

    def __init__(self, timeout: float = REQUEST_TIMEOUT) -> None:
        self.timeout = timeout
        self._local = threading.local()

    @property
    def requests_made(self) -> int:
        return _HTTP_STATS["requests"]

    def _session(self):
        if requests is None:
            return None
        session = getattr(self._local, "session", None)
        if session is None:
            session = requests.Session()
            session.headers.update(self._headers())
            self._local.session = session
        return session

    @staticmethod
    def _headers(extra: Optional[Dict[str, str]] = None) -> Dict[str, str]:
        headers = {
            "User-Agent": USER_AGENT,
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "ru-RU,ru;q=0.9,en;q=0.7",
            "Cache-Control": "no-cache",
        }
        if extra:
            headers.update(extra)
        return headers

    def fetch(self, url: str, extra_headers: Optional[Dict[str, str]] = None) -> Tuple[int, Optional[str]]:
        """GET → (HTTP-статус, текст). 0 — сетевая ошибка. Никогда не бросает исключений."""
        with _HTTP_LOCK:
            _HTTP_STATS["requests"] += 1

        if requests is not None:
            try:
                response = self._session().get(
                    url,
                    headers=self._headers(extra_headers),
                    timeout=self.timeout,
                    allow_redirects=True,
                )
                if response.status_code == 200:
                    if not response.encoding or response.encoding.lower() == "iso-8859-1":
                        response.encoding = response.apparent_encoding or "utf-8"
                    return 200, response.text
                log.debug("HTTP %s: %s", response.status_code, url[:120])
                return response.status_code, None
            except Exception as exc:  # noqa: BLE001
                log.debug("HTTP ошибка (%s): %s", type(exc).__name__, url[:120])
                return 0, None

        # Фолбэк на стандартную библиотеку.
        import urllib.error
        import urllib.request

        request = urllib.request.Request(url, headers=self._headers(extra_headers))
        try:
            with urllib.request.urlopen(request, timeout=self.timeout) as response:  # noqa: S310
                charset = response.headers.get_content_charset() or "utf-8"
                return response.status, response.read().decode(charset, errors="replace")
        except urllib.error.HTTPError as exc:
            return exc.code, None
        except Exception as exc:  # noqa: BLE001
            log.debug("urllib ошибка (%s): %s", type(exc).__name__, url[:120])
            return 0, None

    def get(self, url: str, extra_headers: Optional[Dict[str, str]] = None) -> Optional[str]:
        """Текст ответа при HTTP 200, иначе None."""
        status, text = self.fetch(url, extra_headers)
        return text if status == 200 else None

    def get_bytes(self, url: str, insecure_ok: bool = True) -> Optional[bytes]:
        """
        Бинарный GET (xlsx и т.п.). Росстат периодически отдаёт цепочку сертификатов,
        которую не проверяет certifi, поэтому при SSL-ошибке повторяем без проверки
        (только публичные статданные, без авторизации).
        """
        with _HTTP_LOCK:
            _HTTP_STATS["requests"] += 1

        if requests is None:
            import ssl
            import urllib.request

            context = None
            if insecure_ok:
                context = ssl._create_unverified_context()  # noqa: S323
            request = urllib.request.Request(url, headers=self._headers())
            try:
                with urllib.request.urlopen(request, timeout=self.timeout * 3, context=context) as response:  # noqa: S310
                    return response.read()
            except Exception as exc:  # noqa: BLE001
                log.debug("urllib bytes ошибка (%s): %s", type(exc).__name__, url[:120])
                return None

        for verify in ((True, False) if insecure_ok else (True,)):
            try:
                response = self._session().get(url, headers=self._headers(), timeout=self.timeout * 3, verify=verify)
                if response.status_code == 200:
                    return response.content
                log.debug("HTTP %s: %s", response.status_code, url[:120])
                return None
            except Exception as exc:  # noqa: BLE001
                if verify and insecure_ok:
                    log.warning("SSL-проверка не прошла (%s), повторяю без проверки сертификата: %s",
                                type(exc).__name__, url[:80])
                    continue
                log.debug("HTTP bytes ошибка (%s): %s", type(exc).__name__, url[:120])
                return None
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
    """Ищет в тексте цену и нормализует её к рублям за килограмм."""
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
    med = median(candidates)
    filtered = [c for c in candidates if med / 3.0 <= c <= med * 3.0]
    return round(median(filtered), 2)


# --------------------------------------------------------------------------------------
# Сопоставление названий
# --------------------------------------------------------------------------------------

_STOPWORDS = {
    "свежий", "свежая", "свежее", "свежие", "замороженный", "замороженная",
    "охлажденный", "охлажденная", "охлаждённый", "в", "на", "с", "и", "для",
    "из", "по", "от", "до", "без", "шт", "штук", "упаковка", "упак", "ассортименте",
    "вес", "весовой", "фасованный", "вакуум", "вакуумная", "уп",
}

# Слова-маркеры другой категории товара: если они есть в карточке, но не в запросе,
# сходство штрафуется, чтобы «молоко» не усреднялось со сгущённым.
_CONFLICT_PREFIXES = (
    "сгущ", "сух", "кокос", "миндал", "соев", "овсян", "коз", "топлен", "безлакт",
    "растительн", "обезжир", "крахмал", "хлебц", "мука", "пакетик", "консерв",
    "детск", "мороженое", "смесь", "напиток", "йогурт", "кефир", "сливочн",
    "оливков", "подсолнечн", "кунжутн", "пальмов", "рапсов", "творожн", "плавлен",
    "копчен", "солен", "маринован", "вялен", "перепел", "страус", "гусин", "утин",
    "заморож", "фри", "хлопья", "каша", "готов", "отварн", "салат", "суп", "соус",
    "чипс", "печенье", "сдобн", "нарезк", "полуфабрикат", "котлет", "наггетс",
    "пюре", "сок", "нектар", "шоколад", "глазур", "паста", "урбеч", "цукат",
    "варень", "джем", "эфирн", "сушен", "засахар", "конфет", "мармелад", "зефир",
    "мраморн", "рибай", "стейк", "тибон", "стриплойн", "миньон", "премиум", "элитн",
    "халяль", "фермерск", "органик", "крафт", "тушен", "колбас", "сосиск", "паштет",
    "буженин", "карбонад", "азу", "гуляш", "рагу", "плов", "запекан", "тефтел",
    "фрикадел", "маринад", "брезаол", "прошутто", "хамон", "бастурм", "джерки",
)


def _normalize_name(text: str) -> str:
    text = (text or "").lower().replace("ё", "е")
    text = re.sub(r"[^0-9a-zа-я]+", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def _stem(word: str) -> str:
    for suffix in (
        "ами", "ями", "ого", "его", "ому", "ему", "ыми", "ими", "ая", "яя", "ое",
        "ее", "ые", "ие", "ой", "ей", "ий", "ый", "ов", "ев", "ах", "ях", "ам",
        "ям", "ом", "ем", "у", "ю", "а", "я", "ы", "и", "е", "о", "ь",
    ):
        if len(word) - len(suffix) >= 4 and word.endswith(suffix):
            return word[: -len(suffix)]
    return word


def _is_adjective(token: str) -> bool:
    return token.endswith(("ая", "яя", "ый", "ий", "ой", "ое", "ее", "ые", "ие"))


def _stems(text: str) -> List[Tuple[str, float]]:
    """Основы слов запроса с весом: существительные важнее прилагательных."""
    result: List[Tuple[str, float]] = []
    seen = set()
    for token in _normalize_name(text).split():
        if len(token) < 4 or token in _STOPWORDS or not any(ch.isalpha() for ch in token):
            continue
        stem = _stem(token)
        if not stem or stem in seen:
            continue
        seen.add(stem)
        result.append((stem, 0.5 if _is_adjective(token) else 1.0))
    return result


def _stem_match(left: str, right: str) -> bool:
    """Грубое совпадение основ: «гречк»~«гречнев», «грудк»~«грудка», «молок»~«молочн»."""
    shortest = min(len(left), len(right))
    return shortest >= 3 and left[:4] == right[:4]


def name_relevance(query: str, title: str) -> float:
    """Взвешенная доля совпавших основ запроса в названии карточки (0..1)."""
    query_stems = _stems(query)
    if not query_stems:
        return 0.0
    title_low = _normalize_name(title)
    title_stems = [stem for stem, _ in _stems(title)]
    matched = sum(
        weight for stem, weight in query_stems
        if any(_stem_match(stem, other) for other in title_stems)
    )
    total = sum(weight for _, weight in query_stems)
    score = matched / total if total else 0.0
    query_low = _normalize_name(query)
    for bad in _CONFLICT_PREFIXES:
        if bad in title_low and bad not in query_low:
            score -= 0.6
            break
    return max(0.0, min(1.0, score))


# --------------------------------------------------------------------------------------
# Источник 1: Ценомер
# --------------------------------------------------------------------------------------

class TsenomerSource:
    """
    Открытый мониторинг средних розничных цен: https://tsenomer.ru/produkti/<slug>/
    Страницы чистые, без капчи; цены публикуются в рублях за кг.
    """

    name = "Ценомер"

    def __init__(self, http: HttpClient) -> None:
        self.http = http
        self.healthy: Optional[bool] = None
        self._lock = threading.Lock()
        self._cache: Dict[str, Optional[str]] = {}

    def probe(self) -> bool:
        """Однократная проверка доступности источника."""
        with self._lock:
            if self.healthy is not None:
                return self.healthy
        html = self._fetch("moloko")
        self.healthy = bool(html and self._looks_like_page(html))
        if self.healthy:
            log.info("Ценомер: доступен")
        else:
            log.warning(
                "Ценомер: источник недоступен (HTTP 5xx/TLS или обрезанная страница) — "
                "используем резервные источники"
            )
        return self.healthy

    @staticmethod
    def _looks_like_page(html: str) -> bool:
        low = html.lower()
        if len(html) < 3000:
            return False
        # Сайт периодически отдаёт обрезанную страницу (PHP fatal + метка hyper cache).
        if "hyper cache gzip" in low and "</html>" not in low:
            return False
        return ("<table" in low or "</html>" in low) and ("руб" in low or "₽" in low)

    def _fetch(self, slug: str) -> Optional[str]:
        cached = self._cache.get(slug)
        if cached is not None:
            return cached
        urls = [
            f"{TSENOMER_BASE}/produkti/{slug}/",
            f"http://tsenomer.ru/produkti/{slug}/",
            f"http://www.tsenomer.ru/produkti/{slug}/",
        ]
        html = None
        for url in urls:
            html = self.http.get(url)
            if html and self._looks_like_page(html):
                break
            html = None
            time.sleep(SLEEP_BETWEEN_REQUESTS)
        self._cache[slug] = html
        return html

    def lookup(self, ingredient: Dict[str, Any]) -> Tuple[Optional[float], str]:
        if self.healthy is False:
            return None, ""
        name = str(ingredient.get("name") or "").strip()
        slug = TSENOMER_SLUGS.get(_normalize_name(name)) or slugify(name).replace("_", "-")
        html = self._fetch(slug)
        if not html:
            return None, ""
        price = self._parse(html, name)
        if price is None:
            return None, ""
        return price, f"{self.name}: /produkti/{slug}/"

    def _parse(self, html: str, name: str) -> Optional[float]:
        soup = BeautifulSoup(html, "html.parser") if BeautifulSoup is not None else None

        # 1) таблицы: ищем строку с названием продукта и ценой
        table_prices: List[float] = []
        if soup is not None:
            for row in soup.find_all("tr"):
                row_text = row.get_text(" ", strip=True)
                if name_relevance(name, row_text) < 0.55:
                    continue
                price = extract_price_per_kg(row_text)
                if price is not None:
                    table_prices.append(price)
        if table_prices:
            return round(median(table_prices), 2)

        # 2) текст страницы: предложения со словами «средн»/«цена»
        text = strip_tags(html)
        sentence_prices: List[float] = []
        for sentence in re.split(r"(?<=[.!?])\s+", text):
            low = sentence.lower()
            if "средн" not in low and "цена" not in low:
                continue
            price = extract_price_per_kg(sentence)
            if price is not None:
                sentence_prices.append(price)
        if sentence_prices:
            return round(median(sentence_prices), 2)

        # 3) последний шанс: любая цена за кг на странице
        return extract_price_per_kg(text)


# --------------------------------------------------------------------------------------
# Источник 2a: открытые каталоги розницы (Vkusvill, SSR-цены без капчи)
# --------------------------------------------------------------------------------------

_WEIGHT_RE = re.compile(r"(\d+(?:[.,]\d+)?)\s*(кг|гр|грамм|г|мл|л)\b", re.IGNORECASE)
_MULTIPACK_RE = re.compile(
    r"(\d+)\s*[xх×]\s*(\d+(?:[.,]\d+)?)\s*(кг|гр|грамм|г|мл|л)\b", re.IGNORECASE
)
_UNIT_RE = re.compile(r"/\s*(кг|шт)", re.IGNORECASE)
_CARD_SPLIT_RE = re.compile(r'(?=<div class="ProductCard js-product)')


def parse_vkusvill_cards(html: str) -> List[Dict[str, Any]]:
    """Разбирает карточки поиска Vkusvill → [{'title', 'price', 'unit'}]."""
    cards: List[Dict[str, Any]] = []

    if BeautifulSoup is not None:
        soup = BeautifulSoup(html, "html.parser")
        for node in soup.select(".ProductCard"):
            image = node.select_one("img.ProductCard__imageImg")
            title = ""
            if image is not None:
                title = (image.get("title") or image.get("alt") or "").strip()
            price_node = node.select_one(".js-datalayer-catalog-list-price")
            price_text = node.select_one(".ProductCard__price")
            price = as_float(price_node.get_text(" ", strip=True)) if price_node else None
            block = re.sub(r"\s+", " ", price_text.get_text(" ", strip=True)) if price_text else ""
            if price is None:
                match = re.search(r"(\d+(?:[.,]\d+)?)", block)
                price = as_float(match.group(1)) if match else None
            if not title or price is None:
                continue
            unit_match = _UNIT_RE.search(block)
            unit = unit_match.group(1).lower() if unit_match else ""
            cards.append({"title": title, "price": price, "unit": unit})
        if cards:
            return cards

    # Фолбэк без BeautifulSoup — те же данные регулярными выражениями.
    for chunk in _CARD_SPLIT_RE.split(html)[1:]:
        image = re.search(r'class="ProductCard__imageImg"[^>]*(?:title|alt)="([^"]*)"', chunk)
        title = image.group(1).strip() if image else ""
        price_match = re.search(r'class="js-datalayer-catalog-list-price hidden">([\d.,]+)<', chunk)
        price = as_float(price_match.group(1)) if price_match else None
        block_match = re.search(r"(?s)class=\"ProductCard__price\".{0,400}?</div>", chunk)
        block = strip_tags(block_match.group(0)) if block_match else ""
        if price is None:
            number = re.search(r"(\d+(?:[.,]\d+)?)", block)
            price = as_float(number.group(1)) if number else None
        unit_match = _UNIT_RE.search(block)
        unit = unit_match.group(1).lower() if unit_match else ""
        if title and price is not None:
            cards.append({"title": title, "price": price, "unit": unit})
    return cards


def _eggs_per_kg(title: str) -> Optional[float]:
    """Количество килограммов в упаковке яиц (по категории и числу штук)."""
    low = _normalize_name(title)
    weight = DEFAULT_EGG_WEIGHT_G
    for marker, grams in EGG_WEIGHT_G.items():
        if marker in low:
            weight = grams
            break
    count_match = re.search(r"(\d+)\s*(?:шт|штук)", low)
    count = int(count_match.group(1)) if count_match else DEFAULT_EGGS_PER_PACK
    if count <= 0:
        return None
    return count * weight / 1000.0


def _measure_to_kg(amount: float, measure: str) -> float:
    measure = measure.lower()
    if measure == "кг":
        return amount
    if measure in ("г", "гр", "грамм"):
        return amount / 1000.0
    if measure == "л":
        return amount
    return amount / 1000.0  # мл — плотность ≈ 1 кг/л


def card_price_per_kg(card: Dict[str, Any]) -> Optional[float]:
    """Нормализует цену карточки к рублям за килограмм."""
    price = as_float(card.get("price"))
    if price is None or price <= 0:
        return None
    title = str(card.get("title") or "")
    unit = str(card.get("unit") or "").lower()

    if unit == "кг":
        per_kg = price
    else:
        multipack = _MULTIPACK_RE.search(title)
        if multipack:
            packs = as_float(multipack.group(1)) or 0.0
            amount = as_float(multipack.group(2))
            kg = packs * _measure_to_kg(amount, multipack.group(3)) if amount else 0.0
            if kg <= 0:
                return None
            per_kg = price / kg
        else:
            weight_match = _WEIGHT_RE.search(title)
            if weight_match:
                amount = as_float(weight_match.group(1))
                if amount is None or amount <= 0:
                    return None
                kg = _measure_to_kg(amount, weight_match.group(2))
                per_kg = price / kg
            elif "яйц" in _normalize_name(title):
                kg = _eggs_per_kg(title)
                if not kg:
                    return None
                per_kg = price / kg
            else:
                return None

    if not (MIN_PLAUSIBLE_PRICE <= per_kg <= MAX_PLAUSIBLE_PRICE):
        return None
    return round(per_kg, 2)


# --------------------------------------------------------------------------------------
# Источник 1a: официальная статистика Росстата (средние цены по РФ)
# --------------------------------------------------------------------------------------

_XLSX_NS = {"m": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}
_ROSSTAT_UNIT_RE = re.compile(
    r",\s*(10\s*шт\.?|кг|л|шт\.?|пара|мл|г|м2|м3|гкал)\s*$", re.IGNORECASE
)

# Каталог → позиция Росстата. Совпадение считается «чётким», если сработал шаблон.
ROSSTAT_MATCHERS: Tuple[Tuple[str, str], ...] = (
    (r"^говядина", "говядина"),
    (r"^свинина", "свинина"),
    (r"^баранина", "баранина"),
    (r"^куры?\b|^курица\b", "куры охлажденные"),
    (r"^масло сливочное", "масло сливочное"),
    (r"^масло подсолнечное", "масло подсолнечное"),
    (r"^молоко(?!.*(сух|сгущ|кокос|миндал|соев|овсян|коз|топл|безлакт))", "молоко питьевое"),
    (r"^сметана", "сметана"),
    (r"^творог(?!.*зернист)", "творог"),
    (r"^кефир", "кефир"),
    (r"^сыр(?!.*(козий|плесен|плавлен|творож))", "сыры твердые"),
    (r"^яйцо куриное", "яйца куриные"),
    (r"^сахар", "сахар-песок"),
    (r"^соль поваренная", "соль поваренная"),
    (r"^мука пшеничная", "мука пшеничная"),
    (r"^рис белый", "рис шлифованный"),
    (r"^гречка", "крупа гречневая"),
    (r"^пшено", "пшено"),
    (r"^макарон", "макаронные изделия"),
    (r"^вермишель", "вермишель"),
    (r"^картофель", "картофель"),
    (r"^капуста белокочанная", "капуста белокочанная"),
    (r"^лук репчатый", "лук репчатый"),
    (r"^морковь", "морковь"),
    (r"^свекла|^свёкла", "свекла"),
    (r"^огур(?!.*(солен|маринован))", "огурцы свежие"),
    (r"^помидор", "помидоры свежие"),
    (r"^яблок", "яблоки"),
    (r"^банан", "бананы"),
    (r"^хлеб (белый|пшеничный)", "хлеб и булочные изделия из пшеничной"),
    (r"^хлеб (ржаной|бородинский)", "хлеб из ржаной муки"),
)


def _xlsx_shared_strings(zf: "zipfile.ZipFile") -> List[str]:
    try:
        root = ET.fromstring(zf.read("xl/sharedStrings.xml"))
    except KeyError:
        return []
    return [
        "".join(node.text or "" for node in si.iter() if node.tag.endswith("}t"))
        for si in root.findall("m:si", _XLSX_NS)
    ]


def _xlsx_col_index(ref: str) -> int:
    match = re.match(r"([A-Z]+)", ref or "")
    if not match:
        return 0
    index = 0
    for char in match.group(1):
        index = index * 26 + ord(char) - 64
    return index


def _xlsx_rows(zf: "zipfile.ZipFile", sheet_path: str, shared: List[str]) -> Dict[int, Dict[int, str]]:
    root = ET.fromstring(zf.read(sheet_path))
    rows: Dict[int, Dict[int, str]] = {}
    for row in root.iter():
        if not row.tag.endswith("}row"):
            continue
        values: Dict[int, str] = {}
        for cell in row:
            if not cell.tag.endswith("}c"):
                continue
            ctype = cell.get("t")
            value_node = cell.find("m:v", _XLSX_NS)
            if ctype == "inlineStr":
                inline = cell.find("m:is", _XLSX_NS)
                value = (
                    "".join(n.text or "" for n in inline.iter() if n.tag.endswith("}t"))
                    if inline is not None else ""
                )
            elif value_node is None:
                continue
            elif ctype == "s":
                try:
                    value = shared[int(value_node.text or 0)]
                except (IndexError, ValueError):
                    continue
            else:
                value = value_node.text or ""
            values[_xlsx_col_index(cell.get("r", ""))] = value
        rows[int(row.get("r") or 0)] = values
    return rows


def parse_rosstat_xlsx(data: bytes) -> List[Dict[str, Any]]:
    """
    Читает .xlsx Росстата без openpyxl: zipfile + ElementTree.
    Возвращает позиции «Наименование — цена за кг» (яйца пересчитаны с десятка).
    """
    items: Dict[str, Dict[str, Any]] = {}
    with zipfile.ZipFile(io.BytesIO(data)) as zf:
        shared = _xlsx_shared_strings(zf)
        workbook = zf.read("xl/workbook.xml").decode("utf-8", "replace")
        rels = zf.read("xl/_rels/workbook.xml.rels").decode("utf-8", "replace")
        rel_map = dict(re.findall(r'Id="(rId\d+)"[^>]*Target="([^"]+)"', rels))
        sheets = re.findall(r'<sheet name="([^"]+)"[^>]*r:id="(rId\d+)"', workbook)

        year_sheets = [(name, rid) for name, rid in sheets if name.strip().isdigit()]
        year_sheets.sort(key=lambda pair: int(pair[0].strip()), reverse=True)
        if not year_sheets:
            year_sheets = sheets

        for _, rid in year_sheets:
            target = rel_map.get(rid, "")
            path = "xl/" + target.lstrip("/").replace("xl/", "")
            try:
                rows = _xlsx_rows(zf, path, shared)
            except Exception as exc:  # noqa: BLE001
                log.debug("Росстат: не удалось прочитать лист %s: %s", path, exc)
                continue

            header_row = 0
            for row_num in sorted(rows):
                first = str(rows[row_num].get(1, "")).strip().lower()
                if first.startswith("наименование") or first.startswith("показатель"):
                    header_row = row_num
                    break

            for row_num in sorted(rows):
                if row_num <= header_row:
                    continue
                values = rows[row_num]
                name = str(values.get(1, "")).strip()
                if not name:
                    continue
                numbers = []
                for col in sorted(values):
                    if col < 2:
                        continue
                    number = as_float(values[col])
                    if number is not None and 0 < number < 1_000_000:
                        numbers.append(number)
                if not numbers:
                    continue
                raw_price = numbers[-1]

                unit_match = _ROSSTAT_UNIT_RE.search(name)
                if not unit_match:
                    continue
                unit = unit_match.group(1).lower().replace(".", "").strip()
                if unit == "кг" or unit == "л":
                    per_kg = raw_price
                elif unit.startswith("10") and "шт" in unit:
                    per_kg = raw_price / ROSSTAT_EGG_PACK_KG
                else:
                    continue
                if not (MIN_PLAUSIBLE_PRICE <= per_kg <= MAX_PLAUSIBLE_PRICE):
                    continue

                key = _normalize_name(name)
                if key in items:
                    continue
                items[key] = {
                    "name": name,
                    "unit": unit,
                    "rawPrice": round(raw_price, 2),
                    "perKg": round(per_kg, 2),
                }
    return list(items.values())


class RosstatProvider:
    """Официальные средние потребительские цены РФ с кэшем на 7 дней."""

    name = "Росстат"

    def __init__(self, http: HttpClient) -> None:
        self.http = http
        self.items: List[Dict[str, Any]] = []
        self.healthy: Optional[bool] = None
        self.updated_at: Optional[str] = None
        self.source_url: Optional[str] = None
        self._lock = threading.Lock()

    # --- кэш ---
    def _load_cache(self) -> Optional[Dict[str, Any]]:
        cache = load_json(ROSSTAT_CACHE_PATH)
        if not isinstance(cache, dict) or not isinstance(cache.get("items"), list):
            return None
        return cache

    @staticmethod
    def _is_fresh(updated_at: Optional[str]) -> bool:
        if not updated_at:
            return False
        try:
            moment = dt.datetime.fromisoformat(updated_at.replace("Z", "+00:00"))
        except ValueError:
            return False
        return dt.datetime.now(dt.timezone.utc) - moment < dt.timedelta(days=ROSSTAT_TTL_DAYS)

    def _apply_cache(self, cache: Dict[str, Any]) -> None:
        self.items = [item for item in cache["items"] if isinstance(item, dict) and item.get("perKg")]
        self.updated_at = str(cache.get("updatedAt") or "")
        self.source_url = str(cache.get("sourceUrl") or "")
        self.healthy = bool(self.items)

    def probe(self) -> bool:
        with self._lock:
            if self.healthy is not None:
                return self.healthy

        cache = self._load_cache()
        if cache and self._is_fresh(cache.get("updatedAt")):
            self._apply_cache(cache)
            log.info(
                "Росстат: кэш от %s, позиций %d — обновление не требуется",
                self.updated_at, len(self.items),
            )
            return self.healthy

        if cache:
            log.info("Росстат: кэш от %s устарел — обновляю", cache.get("updatedAt"))
        else:
            log.info("Росстат: кэша нет — скачиваю статистику")

        if self._refresh():
            return True

        if cache:
            self._apply_cache(cache)
            log.warning(
                "Росстат: обновление не удалось, использую кэш от %s (%d позиций)",
                self.updated_at, len(self.items),
            )
        else:
            self.healthy = False
            log.warning("Росстат: статистика недоступна, источник пропущен")
        return bool(self.healthy)

    def _refresh(self) -> bool:
        page = self.http.get_bytes(ROSSTAT_PAGE)
        if not page:
            log.warning("Росстат: страница статистики не загрузилась")
            return False
        html = page.decode("utf-8", errors="replace")

        links = re.findall(r'href="([^"]+\.xlsx)"', html, re.IGNORECASE)
        weekly = [link for link in links if "nedel_sred_cen" in link.lower()]
        monthly = [link for link in links if "sred_potreb_cen" in link.lower()]

        def monthly_key(link: str) -> Tuple[int, int]:
            match = re.search(r"sred_potreb_cen_(\d{2})-(\d{4})", link, re.IGNORECASE)
            if match:
                return int(match.group(2)), int(match.group(1))
            year = re.search(r"sred_potreb_cen_(\d{4})", link, re.IGNORECASE)
            return (int(year.group(1)), 12) if year else (0, 0)

        monthly.sort(key=monthly_key, reverse=True)
        candidates = weekly[:1] + monthly[:1]
        if not candidates:
            log.warning("Росстат: на странице не найдено ссылок на xlsx")
            return False

        for link in candidates:
            url = link if link.startswith("http") else "https://rosstat.gov.ru" + link
            data = self.http.get_bytes(url)
            if not data:
                continue
            try:
                items = parse_rosstat_xlsx(data)
            except Exception as exc:  # noqa: BLE001
                log.warning("Росстат: не удалось разобрать %s: %s", url, exc)
                continue
            if len(items) < 10:
                log.warning("Росстат: в %s найдено только %d позиций — пропускаю", url, len(items))
                continue

            self.items = items
            self.updated_at = utc_now_iso()
            self.source_url = url
            self.healthy = True
            save_json(ROSSTAT_CACHE_PATH, {
                "updatedAt": self.updated_at,
                "sourceUrl": url,
                "items": items,
            })
            log.info("Росстат: загружено %d позиций из %s", len(items), url.split("/")[-1])
            return True

        return False

    # --- поиск ---
    def lookup(self, ingredient: Dict[str, Any]) -> Tuple[Optional[float], str]:
        if not self.items:
            return None, ""
        name = _normalize_name(str(ingredient.get("name") or ""))
        if not name:
            return None, ""

        for pattern, needle in ROSSTAT_MATCHERS:
            if not re.search(pattern, name):
                continue
            candidates = [item for item in self.items if needle in _normalize_name(item["name"])]
            if not candidates:
                continue
            row = min(candidates, key=lambda item: float(item["perKg"]))
            return round(float(row["perKg"]), 2), f"{self.name}: {row['name']}"

        # Общий фолбэк: близкое совпадение названий.
        scored = [
            (name_relevance(name, item["name"]), item)
            for item in self.items
        ]
        scored = [pair for pair in scored if pair[0] >= 0.75]
        if not scored:
            return None, ""
        best = max(scored, key=lambda pair: pair[0])[1]
        return round(float(best["perKg"]), 2), f"{self.name}: {best['name']}"


class CatalogSource:
    """Поиск по открытому каталогу с SSR-ценами (Vkusvill)."""

    name = "Vkusvill (каталог)"

    def __init__(self, http: HttpClient) -> None:
        self.http = http
        self.healthy: Optional[bool] = None
        self._lock = threading.Lock()
        self._cache: Dict[str, List[Dict[str, Any]]] = {}
        self._cache_lock = threading.Lock()

    def probe(self) -> bool:
        cards = self._search("молоко")
        self.healthy = bool(cards)
        if self.healthy:
            log.info("%s: доступен (%d карточек в пробном запросе)", self.name, len(cards))
        else:
            log.warning("%s: недоступен или разметка изменилась", self.name)
        return self.healthy

    def _search(self, query: str) -> List[Dict[str, Any]]:
        key = _normalize_name(query)
        with self._cache_lock:
            if key in self._cache:
                return self._cache[key]
        html = self.http.get(
            VKUSVILL_SEARCH.format(query=quote_plus(query)),
            extra_headers={"X-Requested-With": "XMLHttpRequest"},
        )
        cards = parse_vkusvill_cards(html) if html else []
        with self._cache_lock:
            self._cache[key] = cards
        return cards

    def lookup(self, ingredient: Dict[str, Any]) -> Tuple[Optional[float], str]:
        if self.healthy is False:
            return None, ""
        name = str(ingredient.get("name") or "").strip()
        if not name:
            return None, ""
        cards = self._search(name)
        if not cards:
            return None, ""

        scored: List[Tuple[float, float, str]] = []
        for card in cards:
            score = name_relevance(name, card["title"])
            if score < 0.55:
                continue
            price = card_price_per_kg(card)
            if price is None:
                continue
            scored.append((score, price, card["title"]))
        if not scored:
            return None, ""

        best = max(score for score, _, _ in scored)
        chosen = [price for score, price, _ in scored if score >= best * 0.9][:12]
        raw_price = lower_quartile(chosen)
        price = round(raw_price * VKUSVILL_MARKET_FACTOR, 2)
        span = f"{min(chosen):.0f}–{max(chosen):.0f} ₽/кг"
        log.debug(
            "%s: %d карточек для «%s» → %s ₽/кг × %.2f = %s ₽/кг (%s)",
            self.name, len(chosen), name, round(raw_price, 2), VKUSVILL_MARKET_FACTOR, price, sorted(chosen),
        )
        return price, (
            f"{self.name}: нижний квартиль {len(chosen)} карточек "
            f"(диапазон {span}) × {VKUSVILL_MARKET_FACTOR:.2f} масс-маркет"
        )


# --------------------------------------------------------------------------------------
# Источник 2a-bis: каталоги масс-маркета (SSR/JSON, авто-проверка при старте)
# --------------------------------------------------------------------------------------

def _json_products(data: Any, out: List[Dict[str, Any]]) -> None:
    """Рекурсивно собирает товары с ценой из JSON-LD/встроенного JSON."""
    if isinstance(data, dict):
        name = data.get("name")
        offers = data.get("offers")
        price = None
        if isinstance(offers, dict):
            price = offers.get("price") or offers.get("lowPrice")
        elif isinstance(offers, list) and offers:
            first = offers[0]
            if isinstance(first, dict):
                price = first.get("price") or first.get("lowPrice")
        if name is None:
            name = data.get("title")
        if isinstance(name, str) and name.strip() and price is not None:
            out.append({"title": name.strip(), "price": as_float(price), "unit": ""})
        for value in data.values():
            if isinstance(value, (dict, list)):
                _json_products(value, out)
    elif isinstance(data, list):
        for item in data:
            _json_products(item, out)


def parse_catalog_products(html: str) -> List[Dict[str, Any]]:
    """
    Универсальный разбор SSR-каталогов: JSON-LD (Product/ItemList),
    встроенный JSON вида {"name": "...", "price": "..."} и микроразметка.
    """
    products: List[Dict[str, Any]] = []

    for block in re.findall(r'(?is)<script[^>]*application/ld\+json[^>]*>(.*?)</script>', html):
        try:
            data = json.loads(block.strip())
        except Exception:  # noqa: BLE001
            continue
        _json_products(data, products)

    for match in re.finditer(
        r'"name"\s*:\s*"([^"]{3,140})"[^{}]{0,300}?"price"\s*:\s*"?([\d]+(?:[.,]\d+)?)', html
    ):
        products.append({"title": match.group(1), "price": as_float(match.group(2)), "unit": ""})
    for match in re.finditer(
        r'"price"\s*:\s*"?([\d]+(?:[.,]\d+)?)"?[^{}]{0,300}?"name"\s*:\s*"([^"]{3,140})"', html
    ):
        products.append({"title": match.group(2), "price": as_float(match.group(1)), "unit": ""})

    for match in re.finditer(r'itemprop="price"[^>]*content="([\d.,]+)"', html):
        window = html[max(0, match.start() - 600): match.start()]
        names = re.findall(r'itemprop="name"[^>]*content="([^"]{3,140})"', window)
        if names:
            products.append({"title": names[-1], "price": as_float(match.group(1)), "unit": ""})

    unique: Dict[Tuple[str, float], Dict[str, Any]] = {}
    for product in products:
        if not product["title"] or product["price"] is None:
            continue
        unique[(product["title"].lower(), product["price"])] = product
    return list(unique.values())


class MassMarketSource:
    """
    Каталоги масс-маркета (Metro, Ашан): SSR/JSON без JS.
    При старте проверяем, кто отдаёт 200 и товары с ценами; работаем с первым живым.
    К цене применяется коэффициент 0.95 (сетевая наценка к средней по РФ).
    """

    name = "Масс-маркет"

    def __init__(self, http: HttpClient) -> None:
        self.http = http
        self.healthy: Optional[bool] = None
        self.site: Optional[Tuple[str, str, float]] = None
        self._lock = threading.Lock()
        self._cache: Dict[str, List[Dict[str, Any]]] = {}
        self._cache_lock = threading.Lock()

    def probe(self) -> bool:
        with self._lock:
            if self.healthy is not None:
                return self.healthy

        statuses: List[str] = []
        for site_name, template, factor in MASS_MARKET_SITES:
            url = template.format(query=quote_plus("молоко"))
            status, html = self.http.fetch(url)
            count = 0
            if status == 200 and html:
                cards = parse_catalog_products(html)
                count = len([c for c in cards if card_price_per_kg(c) is not None])
            statuses.append(f"{site_name} HTTP {status or 'ERR'} ({count} товаров)")
            if count >= 3:
                self.site = (site_name, template, factor)
                self.healthy = True
                log.info("Масс-маркет: работает %s (%d товаров, коэффициент %.2f)",
                         site_name, count, factor)
                return True
            time.sleep(SLEEP_BETWEEN_REQUESTS)

        self.healthy = False
        log.warning("Масс-маркет: ни один каталог не отдал цены — %s", "; ".join(statuses))
        return False

    def _search(self, query: str) -> List[Dict[str, Any]]:
        if not self.site:
            return []
        key = _normalize_name(query)
        with self._cache_lock:
            if key in self._cache:
                return self._cache[key]
        url = self.site[1].format(query=quote_plus(query))
        html = self.http.get(url, extra_headers={"X-Requested-With": "XMLHttpRequest"})
        cards = parse_catalog_products(html) if html else []
        with self._cache_lock:
            self._cache[key] = cards
        return cards

    def lookup(self, ingredient: Dict[str, Any]) -> Tuple[Optional[float], str]:
        if self.healthy is False or not self.site:
            return None, ""
        name = str(ingredient.get("name") or "").strip()
        if not name:
            return None, ""
        cards = self._search(name)
        if not cards:
            return None, ""

        scored: List[Tuple[float, float]] = []
        for card in cards:
            score = name_relevance(name, card["title"])
            if score < 0.55:
                continue
            price = card_price_per_kg(card)
            if price is None:
                continue
            scored.append((score, price))
        if not scored:
            return None, ""

        best = max(score for score, _ in scored)
        chosen = [price for score, price in scored if score >= best * 0.9][:12]
        raw_price = lower_quartile(chosen)
        price = round(raw_price * self.site[2], 2)
        return price, f"Масс-маркет ({self.site[0]}): {len(chosen)} товаров × {self.site[2]:.2f}"


# --------------------------------------------------------------------------------------
# Источник 2b: поисковая выдача Яндекс / Mail.ru
# --------------------------------------------------------------------------------------

class SearchSource:
    """
    Резерв: сниппеты Яндекса и Mail.ru Поиска.
    Заголовки браузера, переход по редиректам, распознавание капчи/логин-стены.
    """

    name = "Поиск (Яндекс/Mail.ru)"

    def __init__(self, http: HttpClient) -> None:
        self.http = http
        self.healthy: Optional[bool] = None
        self._lock = threading.Lock()

    def probe(self) -> bool:
        with self._lock:
            if self.healthy is not None:
                return self.healthy
        snippets = self._search("куриная грудка цена за кг")
        self.healthy = bool(snippets)
        if self.healthy:
            log.info("%s: доступен", self.name)
        else:
            log.warning("%s: капча/логин-стена — источник пропущен в этом запуске", self.name)
        return self.healthy

    def _search(self, query: str) -> List[str]:
        providers = (self._yandex, self._mailru)
        for provider in providers:
            try:
                snippets = provider(query)
            except Exception as exc:  # noqa: BLE001
                log.debug("%s: %s", provider.__name__, exc)
                snippets = []
            if snippets:
                return snippets
            time.sleep(SLEEP_BETWEEN_REQUESTS)
        return []

    @staticmethod
    def _looks_blocked(html: str, final_url: str = "") -> bool:
        low = html.lower()
        return (
            "showcaptcha" in final_url.lower()
            or "account.mail.ru/login" in final_url.lower()
            or "верификация" in low
            or "подтвердите, что запросы" in low
            or "captcha" in low and "smartcaptcha" in low
        )

    def _yandex(self, query: str) -> List[str]:
        url = "https://yandex.ru/search/?text=" + quote_plus(query) + "&lr=213"
        html = self.http.get(url)
        if not html or self._looks_blocked(html):
            return []
        return self._snippets_from_html(html, ("li.serp-item", ".serp-item", ".Organic"))

    def _mailru(self, query: str) -> List[str]:
        url = "https://go.mail.ru/search?q=" + quote_plus(query)
        html = self.http.get(url)
        if not html or self._looks_blocked(html):
            return []
        return self._snippets_from_html(html, ("li.result", ".result", "[data-testid='serp-item']"))

    @staticmethod
    def _snippets_from_html(html: str, selectors: Sequence[str]) -> List[str]:
        snippets: List[str] = []
        if BeautifulSoup is not None:
            soup = BeautifulSoup(html, "html.parser")
            for selector in selectors:
                for node in soup.select(selector):
                    text = node.get_text(" ", strip=True)
                    if text:
                        snippets.append(text)
                if snippets:
                    break
        if not snippets:
            text = strip_tags(html)
            snippets = [s for s in re.split(r"(?<=[.!?])\s+", text) if "руб" in s.lower() or "₽" in s]
        return snippets[:20]

    def lookup(self, ingredient: Dict[str, Any]) -> Tuple[Optional[float], str]:
        if self.healthy is False:
            return None, ""
        name = str(ingredient.get("name") or "").strip()
        if not name:
            return None, ""
        snippets = self._search(f"{name} цена за кг руб")
        prices = [p for p in (extract_price_per_kg(s) for s in snippets) if p is not None]
        if not prices:
            return None, ""
        return round(median(prices), 2), f"{self.name}: {len(prices)} цен"


# --------------------------------------------------------------------------------------
# Источник 3: свой API (опционально) + оркестратор
# --------------------------------------------------------------------------------------

class ApiSource:
    """Свой источник цен: NUTRIXA_PRICE_API — шаблон URL с {query}."""

    name = "свой API"

    def __init__(self, http: HttpClient) -> None:
        self.http = http
        self.template = os.environ.get("NUTRIXA_PRICE_API", "").strip()
        self.healthy = bool(self.template)

    def probe(self) -> bool:
        if self.healthy:
            log.info("Свой API цен: %s", self.template)
        return self.healthy

    def lookup(self, ingredient: Dict[str, Any]) -> Tuple[Optional[float], str]:
        if not self.healthy:
            return None, ""
        name = str(ingredient.get("name") or "").strip()
        url = self.template.replace("{query}", quote_plus(name))
        payload = self.http.get(url)
        if not payload:
            return None, ""
        price = extract_price_per_kg(payload)
        if price is None:
            return None, ""
        return price, f"{self.name}: {url.split('?')[0]}"


# --------------------------------------------------------------------------------------
# Международные цены: регионы, валюты, ППС и курсы
# --------------------------------------------------------------------------------------

REGIONS = ("RU", "US", "EU", "UK", "KZ", "BY")
REGION_CURRENCY = {"RU": "RUB", "US": "USD", "EU": "EUR", "UK": "GBP", "KZ": "KZT", "BY": "BYN"}
REGION_DECIMALS = {"RU": 2, "US": 2, "EU": 2, "UK": 2, "KZ": 0, "BY": 2}

INTL_CACHE_PATH = BASE_DIR / "intl_cache.json"
FX_TTL_HOURS = 24
PPP_TTL_DAYS = 7

# Аварийные курсы (RUB за 1 единицу валюты) — если все FX-API недоступны.
FX_FALLBACK = {"USD": 82.79, "EUR": 89.87, "GBP": 107.07, "KZT": 0.1775, "BYN": 27.38}

# Базовые ППС-индексы (во сколько раз продукт дороже в регионе при пересчёте по курсу).
# Уточняются автоматически по Numbeo/Всемирному банку; это последний резерв.
PPP_FALLBACK_INDEX = {"US": 1.96, "EU": 1.80, "UK": 1.70, "KZ": 1.05, "BY": 0.80}

# ППС Всемирного банка считается по всей экономике, для продуктов питания берём долю.
WB_FOOD_FACTOR = 0.70

NUMBEO_COUNTRIES = {
    "US": ("United States",),
    "EU": ("Germany", "France", "Spain"),
    "UK": ("United Kingdom",),
    "KZ": ("Kazakhstan",),
    "BY": ("Belarus",),
}
NUMBEO_TIMEOUT = 20

# Резервный открытый индекс цен (USD) для регионов, где Numbeo недоступен.
LIVINGCOST_SLUGS = {"US": "united-states", "UK": "united-kingdom", "EU": "germany", "KZ": "kazakhstan", "BY": "belarus"}

# (ключ, шаблон названия продукта в каталоге, подстрока позиции Numbeo, вес позиции в кг)
ANCHOR_SPECS = (
    ("milk", r"^молоко(?!.*(сух|сгущ|кокос|миндал|соев|овсян|коз|топл|безлакт))", "milk (regular", 1.0),
    ("bread", r"^хлеб", "fresh white bread", 0.5),
    ("rice", r"^рис", "white rice", 1.0),
    ("eggs", r"^яйцо куриное", "eggs (12", 0.696),
    ("cheese", r"^сыр", "local cheese", 1.0),
    ("chicken", r"^(куриная грудка|куриное филе|курица)", "chicken fillets", 1.0),
    ("beef", r"^говядина", "beef round", 1.0),
    ("apples", r"^яблок", "apples", 1.0),
    ("potato", r"^картофель", "potatoes", 1.0),
)

WB_PPP_COUNTRY = {"RUS": "RU", "USA": "US", "DEU": "EU", "GBR": "UK", "KAZ": "KZ", "BLR": "BY"}


def parse_money(text: str) -> Optional[float]:
    """«€1,18», «₸5,205.44», «2.71 BYN» → число."""
    cleaned = re.sub(r"[^\d.,]", "", text or "")
    if not cleaned:
        return None
    if "," in cleaned and "." in cleaned:
        cleaned = cleaned.replace(",", "")
    elif "," in cleaned:
        parts = cleaned.split(",")
        if len(parts[-1]) == 3 and len(parts) > 1 and 1 <= len(parts[0]) <= 3:
            cleaned = cleaned.replace(",", "")
        else:
            cleaned = cleaned.replace(",", ".")
    try:
        return float(cleaned)
    except ValueError:
        return None


def parse_numbeo_food_prices(html: str) -> Dict[str, float]:
    """Возвращает цены-якоря за кг в местной валюте (хлеб/яйца нормализуются)."""
    result: Dict[str, float] = {}
    if not html:
        return result
    soup = BeautifulSoup(html, "html.parser") if BeautifulSoup is not None else None
    rows = []
    if soup is not None:
        for row in soup.select("table.data_wide_table tr"):
            cells = row.find_all("td")
            if len(cells) >= 2:
                rows.append((cells[0].get_text(" ", strip=True), cells[1].get_text(" ", strip=True)))
    if not rows:
        for match in re.finditer(
            r'(?is)<td[^>]*class="[^"]*first_column[^"]*"[^>]*>(.*?)</td>\s*<td[^>]*>(.*?)</td>', html
        ):
            rows.append((strip_tags(match.group(1)), strip_tags(match.group(2))))

    for label, price_text in rows:
        low = label.lower()
        for key, _, needle, weight_kg in ANCHOR_SPECS:
            if needle not in low or key in result:
                continue
            price = parse_money(price_text)
            if price is None or price <= 0:
                continue
            result[key] = round(price / weight_kg, 4)
            break
    return result


LIVINGCOST_NEEDLES = {
    "milk": "milk",
    "bread": "bread",
    "rice": "rice",
    "eggs": "eggs",
    "cheese": "cheese",
    "chicken": "chicken",
    "beef": "steak",
    "apples": "apples",
    "potato": "potato",
}


def parse_livingcost_food_prices(html: str) -> Dict[str, float]:
    """Цены-якоря (USD за кг) с livingcost.org: «Chicken Breast, 1 kg» и т.п."""
    result: Dict[str, float] = {}
    if not html or BeautifulSoup is None:
        return result
    soup = BeautifulSoup(html, "html.parser")
    for row in soup.find_all("tr"):
        name_cell = row.find("th")
        price_cell = row.find("td")
        if name_cell is None or price_cell is None:
            continue
        label = name_cell.get_text(" ", strip=True).lower()
        if not (re.search(r"\bkg\b", label) or "x12" in label or re.search(r"\b1\s*l\b", label)):
            continue
        price_node = price_cell.find("span", attrs={"data-usd": True})
        if price_node is None:
            continue
        price_usd = as_float(price_node.get("data-usd"))
        if not price_usd or price_usd <= 0:
            continue
        for key, needle in LIVINGCOST_NEEDLES.items():
            if key in result or not re.search(rf"\b{needle}\b", label):
                continue
            weight = 1.0
            if key == "eggs":
                weight = 0.696
            else:
                weight_match = re.search(r"([\d.]+)\s*kg", label)
                if weight_match:
                    weight = as_float(weight_match.group(1)) or 1.0
            result[key] = round(price_usd / weight, 4)
            break
    return result


def anchor_for_name(name: str) -> Optional[str]:
    normalized = _normalize_name(name)
    for key, pattern, _, _ in ANCHOR_SPECS:
        if re.search(pattern, normalized):
            return key
    return None


class InternationalPrices:
    """Курсы ЦБ/ЕЦБ + ППС-индексы по открытым данным (Numbeo, Всемирный банк)."""

    def __init__(self, http: HttpClient) -> None:
        self.http = http
        self.fx: Dict[str, float] = {}
        self.anchors: Dict[str, Dict[str, float]] = {}
        self.indices: Dict[str, float] = {}
        self.fx_updated_at: Optional[str] = None
        self.ppp_updated_at: Optional[str] = None
        self._lock = threading.Lock()

    # ---------- курсы ----------
    @staticmethod
    def _fresh(updated_at: Optional[str], hours: int = FX_TTL_HOURS) -> bool:
        if not updated_at:
            return False
        try:
            moment = dt.datetime.fromisoformat(updated_at.replace("Z", "+00:00"))
        except ValueError:
            return False
        return dt.datetime.now(dt.timezone.utc) - moment < dt.timedelta(hours=hours)

    def _fetch_fx_cbr(self) -> Dict[str, float]:
        payload = self.http.get("https://www.cbr-xml-daily.ru/daily_json.js")
        if not payload:
            return {}
        try:
            data = json.loads(payload)
        except Exception:  # noqa: BLE001
            return {}
        rates: Dict[str, float] = {}
        for code in ("USD", "EUR", "GBP", "KZT", "BYN"):
            value = data.get("Valute", {}).get(code)
            if not value:
                continue
            nominal = as_float(value.get("Nominal")) or 1.0
            rate = as_float(value.get("Value"))
            if rate and nominal:
                rates[code] = round(rate / nominal, 6)
        return rates

    def _fetch_fx_erapi(self) -> Dict[str, float]:
        payload = self.http.get("https://open.er-api.com/v6/latest/RUB")
        if not payload:
            return {}
        try:
            data = json.loads(payload)
        except Exception:  # noqa: BLE001
            return {}
        rates: Dict[str, float] = {}
        for code in ("USD", "EUR", "GBP", "KZT", "BYN"):
            rate = as_float((data.get("rates") or {}).get(code))
            if rate and rate > 0:
                rates[code] = round(1.0 / rate, 6)
        return rates

    def refresh_fx(self) -> None:
        cache = load_json(INTL_CACHE_PATH, default={}) or {}
        if cache.get("fx") and self._fresh(cache.get("fxUpdatedAt")):
            self.fx = {k: float(v) for k, v in cache["fx"].items()}
            self.fx_updated_at = cache.get("fxUpdatedAt")
            return

        rates = self._fetch_fx_cbr() or self._fetch_fx_erapi()
        if rates:
            self.fx = rates
            self.fx_updated_at = utc_now_iso()
            log.info(
                "Курсы валют обновлены: USD %.2f, EUR %.2f, GBP %.2f, KZT %.4f, BYN %.2f",
                rates.get("USD", 0), rates.get("EUR", 0), rates.get("GBP", 0),
                rates.get("KZT", 0), rates.get("BYN", 0),
            )
        else:
            self.fx = dict(FX_FALLBACK)
            self.fx_updated_at = cache.get("fxUpdatedAt") or utc_now_iso()
            log.warning("Курсы валют недоступны — использую резервные значения")

    # ---------- ППС ----------
    def _fetch_numbeo(self, country: str) -> Dict[str, float]:
        url = "https://www.numbeo.com/food-prices/country_result.jsp?country=" + quote_plus(country)
        for attempt in (1, 2):
            status, html = self.http.fetch(url)
            if status == 200 and html:
                return parse_numbeo_food_prices(html)
            log.debug("Numbeo (%s): HTTP %s, попытка %d", country, status, attempt)
            time.sleep(1.0)
        return {}

    def _fetch_livingcost(self, slug: str) -> Dict[str, float]:
        status, html = self.http.fetch(f"https://livingcost.org/cost/{slug}")
        if status == 200 and html:
            return parse_livingcost_food_prices(html)
        log.debug("LivingCost (%s): HTTP %s", slug, status)
        return {}

    def _fetch_wb_ppp(self) -> Dict[str, float]:
        ppp: Dict[str, float] = {}
        for country_code, region in WB_PPP_COUNTRY.items():
            payload = self.http.get(
                f"https://api.worldbank.org/v2/country/{country_code}/indicator/PA.NUS.PPP"
                "?format=json&per_page=3"
            )
            if not payload:
                continue
            try:
                data = json.loads(payload)
            except Exception:  # noqa: BLE001
                continue
            if not isinstance(data, list) or len(data) < 2:
                continue
            for row in data[1] or []:
                value = as_float(row.get("value"))
                if value:
                    ppp[region] = value
                    break
        return ppp

    def refresh_ppp(self, force: bool = False) -> None:
        cache = load_json(INTL_CACHE_PATH, default={}) or {}
        if not force and cache.get("anchors") and self._fresh(cache.get("pppUpdatedAt"), hours=PPP_TTL_DAYS * 24):
            self.anchors = {
                region: {k: float(v) for k, v in values.items()}
                for region, values in cache["anchors"].items()
            }
            self.ppp_updated_at = cache.get("pppUpdatedAt")
            self.indices = {k: float(v) for k, v in (cache.get("indices") or {}).items()}
            return

        anchors: Dict[str, Dict[str, float]] = {}
        for region, countries in NUMBEO_COUNTRIES.items():
            collected: Dict[str, List[float]] = {}
            for country in countries:
                prices = self._fetch_numbeo(country)
                for key, value in prices.items():
                    collected.setdefault(key, []).append(value)
                time.sleep(SLEEP_BETWEEN_REQUESTS)
            if collected:
                anchors[region] = {key: round(median(values), 4) for key, values in collected.items()}

        # Резерв для регионов без Numbeo: открытый индекс livingcost.org (USD).
        for region in ("US", "EU", "UK", "KZ", "BY"):
            if anchors.get(region):
                continue
            slug = LIVINGCOST_SLUGS.get(region)
            if not slug:
                continue
            usd_prices = self._fetch_livingcost(slug)
            fx_usd = self.fx.get("USD")
            fx_local = self.fx.get(REGION_CURRENCY[region])
            if usd_prices and fx_usd and fx_local:
                anchors[region] = {
                    key: round(value * fx_usd / fx_local, 4) for key, value in usd_prices.items()
                }
                log.info("LivingCost (%s): %d якорей", region, len(usd_prices))

        wb_ppp = self._fetch_wb_ppp()
        if wb_ppp:
            rub_ppp = wb_ppp.get("RU")
            if rub_ppp:
                for region in ("US", "EU", "UK", "KZ", "BY"):
                    local_ppp = wb_ppp.get(region)
                    fx = self.fx.get(REGION_CURRENCY[region])
                    if local_ppp and fx:
                        wb_index = (local_ppp / rub_ppp) * fx * WB_FOOD_FACTOR
                        self.indices[region] = round(wb_index, 3)
        for region in ("US", "EU", "UK", "KZ", "BY"):
            self.indices.setdefault(region, PPP_FALLBACK_INDEX[region])

        self.anchors = anchors
        self.ppp_updated_at = utc_now_iso()
        log.info(
            "ППС-индексы: %s",
            ", ".join(f"{r}={self.indices.get(r, 0):.2f}" for r in ("US", "EU", "UK", "KZ", "BY")),
        )
        if anchors:
            log.info("Numbeo-якоря: %s", ", ".join(f"{r}: {len(v)}" for r, v in anchors.items()))

    def refresh(self, force: bool = False) -> None:
        with self._lock:
            self.refresh_fx()
            self.refresh_ppp(force=force)
            save_json(INTL_CACHE_PATH, {
                "fx": self.fx,
                "fxUpdatedAt": self.fx_updated_at,
                "anchors": self.anchors,
                "indices": self.indices,
                "pppUpdatedAt": self.ppp_updated_at,
            })

    # ---------- пересчёт ----------
    def recompute_indices(self, catalog: Dict[str, Any]) -> None:
        """Уточняет ППС-индекс региона по якорям и текущим ценам RU."""
        ru_by_anchor: Dict[str, float] = {}
        for item in catalog.get("ingredients", []):
            if not isinstance(item, dict):
                continue
            key = anchor_for_name(str(item.get("name") or ""))
            price = as_float(item.get("avgPricePerKg"))
            if key and price and key not in ru_by_anchor:
                ru_by_anchor[key] = price
        for region in ("US", "EU", "UK", "KZ", "BY"):
            fx = self.fx.get(REGION_CURRENCY[region])
            if not fx:
                continue
            implied = [
                local * fx / ru_by_anchor[key]
                for key, local in self.anchors.get(region, {}).items()
                if key in ru_by_anchor and ru_by_anchor[key] > 0
            ]
            if len(implied) >= 3:
                self.indices[region] = round(median(implied), 3)

    def local_price(self, ingredient: Dict[str, Any], ru_price: float, region: str) -> Optional[float]:
        if region == "RU":
            return ru_price
        fx = self.fx.get(REGION_CURRENCY[region]) or FX_FALLBACK.get(REGION_CURRENCY[region])
        if not fx or ru_price <= 0:
            return None

        anchor = anchor_for_name(str(ingredient.get("name") or ""))
        if anchor:
            local = self.anchors.get(region, {}).get(anchor)
            if local:
                return round(float(local), REGION_DECIMALS[region])

        index = self.indices.get(region) or PPP_FALLBACK_INDEX[region]
        return round(ru_price / fx * index, REGION_DECIMALS[region])


def ensure_regional_prices(catalog: Dict[str, Any], intl: InternationalPrices) -> int:
    """
    Добавляет объект prices каждому продукту.
    Если есть pricesJson (формат приложения v10) — берём его как базовый,
    чтобы защита ±15% считалась от уже опубликованных цен.
    """
    added = 0
    for item in catalog.get("ingredients", []):
        if not isinstance(item, dict):
            continue
        ru_price = as_float(item.get("avgPricePerKg"))
        if not ru_price or ru_price <= 0:
            continue
        prices = item.get("prices")
        created = not isinstance(prices, dict)
        if created:
            prices = {}
            baseline = item.get("pricesJson")
            if isinstance(baseline, str) and baseline.strip():
                try:
                    parsed = json.loads(baseline)
                except Exception:  # noqa: BLE001
                    parsed = {}
                if isinstance(parsed, dict):
                    for region in REGIONS:
                        value = as_float(parsed.get(region))
                        if value and value > 0:
                            prices[region] = round(value, REGION_DECIMALS[region])
            item["prices"] = prices
        changed = False
        for region in REGIONS:
            if region == "RU":
                target = round(ru_price, REGION_DECIMALS[region])
            else:
                target = intl.local_price(item, ru_price, region)
            if target is None:
                continue
            if prices.get(region) is None:
                prices[region] = target
                changed = True
        if changed:
            added += 1
        if created:
            added += 1
        item["pricesJson"] = json.dumps(prices, ensure_ascii=False, separators=(",", ":"))
    return added


def update_regional_prices(
    ingredient: Dict[str, Any],
    ru_price: float,
    intl: InternationalPrices,
    stats: Dict[str, Any],
    dry_run: bool,
) -> Dict[str, float]:
    """Пересчитывает цены по регионам с защитой ±15% относительно прошлого запуска."""
    previous = ingredient.get("prices")
    previous = previous if isinstance(previous, dict) else {}
    prices: Dict[str, float] = {}
    for region in REGIONS:
        if region == "RU":
            target = round(ru_price, REGION_DECIMALS[region])
        else:
            target = intl.local_price(ingredient, ru_price, region)
            if target is None:
                if previous.get(region) is not None:
                    prices[region] = previous[region]
                continue
            old = as_float(previous.get(region))
            if old and old > 0:
                target, clamped = clamp_price(old, target)
                if clamped:
                    stats["regions_clamped"][region] += 1
        old_value = as_float(previous.get(region))
        if old_value is None or abs(target - old_value) >= 0.01:
            stats["regions_updated"][region] += 1
        prices[region] = target

    if not dry_run:
        ingredient["prices"] = prices
        ingredient["pricesJson"] = json.dumps(prices, ensure_ascii=False, separators=(",", ":"))
    return prices


# --------------------------------------------------------------------------------------
# Оркестратор источников
# --------------------------------------------------------------------------------------

class PriceResolver:
    """Цепочка источников: первый, давший цену, побеждает."""

    def __init__(self, offline: bool = False) -> None:
        self.offline = offline
        self.http = HttpClient()
        self.api = ApiSource(self.http)
        self.rosstat = RosstatProvider(self.http)
        self.mass_market = MassMarketSource(self.http)
        self.catalog = CatalogSource(self.http)
        self.tsenomer = TsenomerSource(self.http)
        self.search = SearchSource(self.http)
        self._start_requests = self.http.requests_made
        self.hits: collections.Counter = collections.Counter()
        self._hits_lock = threading.Lock()

    @property
    def requests_made(self) -> int:
        return self.http.requests_made - self._start_requests

    def probe(self) -> None:
        if self.offline:
            return
        log.info("Проверка источников цен…")
        self.api.probe()
        self.rosstat.probe()
        self.mass_market.probe()
        self.catalog.probe()
        self.tsenomer.probe()
        self.search.probe()

    def resolve(self, ingredient: Dict[str, Any]) -> Tuple[Optional[float], str]:
        if self.offline:
            return None, "offline"
        name = str(ingredient.get("name") or ingredient.get("id") or "").strip()
        if not name:
            return None, "нет названия"

        chain = (
            (self.api, "свой API"),
            (self.rosstat, "Росстат"),
            (self.mass_market, "масс-маркет"),
            (self.catalog, "каталог"),
            (self.tsenomer, "Ценомер"),
            (self.search, "поиск"),
        )
        for source, label in chain:
            if getattr(source, "healthy", True) is False:
                continue
            try:
                price, source_info = source.lookup(ingredient)
            except Exception as exc:  # noqa: BLE001
                log.debug("%s упал на «%s»: %s", label, name, exc)
                continue
            if price is not None:
                with self._hits_lock:
                    self.hits[label] += 1
                return price, source_info
            time.sleep(SLEEP_BETWEEN_REQUESTS)

        return None, "нет данных у источников"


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
    state.setdefault("last_index", 0)
    state.setdefault("indexedOn", {})
    state.setdefault("initialPrices", {})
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
# Ротация и обновление цен
# --------------------------------------------------------------------------------------

def _query_matches_item(query: str, item: Dict[str, Any]) -> bool:
    """Сопоставление запроса --only с продуктом: точное имя/id или префикс без «чужих» слов."""
    wanted = _normalize_name(query)
    if not wanted:
        return False
    name = _normalize_name(str(item.get("name") or ""))
    item_id = _normalize_name(str(item.get("id") or ""))
    if item_id == wanted or name == wanted:
        return True
    if name.startswith(wanted):
        extra = name[len(wanted):].strip()
        return not any(bad in extra for bad in _CONFLICT_PREFIXES)
    if wanted.startswith(name):
        extra = wanted[len(name):].strip()
        return not any(bad in extra for bad in _CONFLICT_PREFIXES)
    return False


def select_targets(
    ingredients: List[Dict[str, Any]],
    state: Dict[str, Any],
    count: int,
    only: Optional[Sequence[str]] = None,
) -> Tuple[List[Dict[str, Any]], int, int]:
    """Возвращает пачку продуктов по кругу, стартовый индекс и общее число продуктов."""
    total = len(ingredients)
    if total == 0:
        return [], 0, 0

    if only:
        selected = [
            item for item in ingredients
            if any(_query_matches_item(query, item) for query in only)
        ]
        return selected, 0, total

    start = int(state.get("last_index") or 0) % total
    count = max(1, min(count, total))
    targets = [ingredients[(start + offset) % total] for offset in range(count)]
    return targets, start, total


def update_prices(
    catalog: Dict[str, Any],
    resolver: PriceResolver,
    state: Dict[str, Any],
    targets: List[Dict[str, Any]],
    index_fallback: bool = True,
    dry_run: bool = False,
    workers: int = DEFAULT_WORKERS,
    offline: bool = False,
    intl: Optional[InternationalPrices] = None,
) -> Dict[str, Any]:
    today = dt.date.today().isoformat()
    stats: Dict[str, Any] = {
        "checked": 0,
        "updated": 0,
        "clamped": 0,
        "capped_total": 0,
        "indexed": 0,
        "kept": 0,
        "changes": [],
        "network": 0,
        "regions_updated": collections.Counter(),
        "regions_clamped": collections.Counter(),
        "sample": None,
    }
    if not targets:
        return stats

    initial_prices: Dict[str, Any] = state.setdefault("initialPrices", {})

    def evaluate(ingredient: Dict[str, Any]) -> Tuple[Optional[float], str]:
        return resolver.resolve(ingredient)

    started = time.time()
    if workers > 1 and len(targets) > 1:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            resolved = list(pool.map(evaluate, targets))
    else:
        resolved = [evaluate(ingredient) for ingredient in targets]
    elapsed = time.time() - started
    stats["network"] = resolver.requests_made
    log.info("Сетевой этап: %d продуктов за %.1f с (%d запросов)", len(targets), elapsed, stats["network"])

    # Индексация — только аварийный режим: сеть недоступна целиком или запуск offline.
    # Если источники работают, но по продукту нет совпадения, цена остаётся как есть.
    any_hit = any(price is not None for price, _ in resolved)
    index_allowed = index_fallback and (offline or not any_hit)
    if index_fallback and not offline and not any_hit:
        log.warning("Ни один источник не вернул цен — включена плавная микро-индексация")

    total = len(targets)

    def refresh_regions(ingredient: Dict[str, Any], ru_price: float) -> None:
        if intl is None:
            return
        prices = update_regional_prices(ingredient, ru_price, intl, stats, dry_run)
        if dry_run and stats["sample"] is None:
            stats["sample"] = (str(ingredient.get("name") or ""), dict(prices))

    for position, (ingredient, (new_price, source)) in enumerate(zip(targets, resolved), start=1):
        name = str(ingredient.get("name") or ingredient.get("id") or "?")
        old_price = as_float(ingredient.get("avgPricePerKg"))
        stats["checked"] += 1
        if old_price is None:
            log.warning("[%d/%d] «%s»: нет исходной цены — пропуск", position, total, name)
            stats["kept"] += 1
            continue

        clamped = False
        capped_total = False
        item_id = str(ingredient.get("id") or "")
        initial_price = as_float(initial_prices.get(item_id)) or old_price
        if new_price is None:
            if index_allowed:
                new_price, source = fallback_index_price(ingredient, state, today)
            if new_price is None:
                stats["kept"] += 1
                log.info("[%d/%d] %s: %s — цена оставлена %.2f ₽/кг", position, total, name, source, old_price)
                refresh_regions(ingredient, old_price)
                continue
        else:
            growth_limit = initial_price * (1.0 + MAX_GROWTH_FROM_INITIAL)
            if new_price > growth_limit:
                new_price = round(growth_limit, 2)
                capped_total = True
            new_price, clamped = clamp_price(old_price, new_price)

        new_price = sanitize_price(new_price)
        if new_price is None:
            stats["kept"] += 1
            log.info("[%d/%d] %s: кандидат вне разумных границ — цена оставлена %.2f ₽/кг", position, total, name, old_price)
            refresh_regions(ingredient, old_price)
            continue

        if abs(new_price - old_price) < 0.01:
            stats["kept"] += 1
            log.debug("[%d/%d] %s: без изменений (%.2f ₽/кг, %s)", position, total, name, old_price, source or "источник")
            refresh_regions(ingredient, old_price)
            continue

        if capped_total:
            stats["capped_total"] += 1
        if clamped:
            stats["clamped"] += 1
            log.warning(
                "[%d/%d] %s: %.2f → %.2f ₽/кг (%+.2f%%), ограничено ±%.0f%%%s (%s)",
                position, total, name, old_price, new_price,
                (new_price - old_price) / old_price * 100.0, MAX_PRICE_JUMP * 100,
                f", потолок +{MAX_GROWTH_FROM_INITIAL * 100:.0f}% от стартовой {initial_price:.2f}" if capped_total else "",
                source,
            )
        else:
            log.info(
                "[%d/%d] %s: %.2f → %.2f ₽/кг (%+.2f%%)%s — %s",
                position, total, name, old_price, new_price,
                (new_price - old_price) / old_price * 100.0,
                f", потолок +{MAX_GROWTH_FROM_INITIAL * 100:.0f}% от стартовой {initial_price:.2f}" if capped_total else "",
                source,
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
        refresh_regions(ingredient, new_price)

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
        return True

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

def parse_only(value: Optional[str]) -> Optional[List[str]]:
    """Разбирает --only, не разрывая десятичные запятые («Молоко 2,5%»)."""
    if not value:
        return None
    parts = re.split(r"[;]\s*|,\s*(?![0-9])", value)
    cleaned = [part.strip() for part in parts if part and part.strip()]
    return cleaned or None


def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Агент обновления каталога Nutrixa: цены, новые рецепты, manifest, git.",
    )
    parser.add_argument("--dry-run", action="store_true", help="проверить несколько продуктов, ничего не записывать и не пушить")
    parser.add_argument("--batch-size", type=int, default=DEFAULT_BATCH_SIZE,
                        help=f"сколько продуктов проверять за запуск (по умолчанию {DEFAULT_BATCH_SIZE})")
    parser.add_argument("--limit", type=int, default=None, help="явно ограничить число продуктов в этом запуске")
    parser.add_argument("--only", type=str, default=None,
                        help="список названий/id через запятую: проверить только их (для тестов)")
    parser.add_argument("--workers", type=int, default=DEFAULT_WORKERS,
                        help=f"параллельных запросов (по умолчанию {DEFAULT_WORKERS})")
    parser.add_argument("--offline", action="store_true", help="не ходить в сеть, только плавная индексация цен")
    parser.add_argument("--no-index", action="store_true", help="отключить микро-индексацию при недоступности сети")
    parser.add_argument("--no-push", action="store_true", help="сделать commit, но не выполнять git push")
    parser.add_argument("--no-git", action="store_true", help="не трогать git вообще")
    parser.add_argument("--verbose", action="store_true", help="подробный вывод в консоль")
    return parser.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = parse_args(argv)
    dry_run: bool = bool(args.dry_run)
    only = parse_only(args.only)
    batch_size = args.limit if args.limit is not None else args.batch_size
    if dry_run and args.limit is None and not only:
        batch_size = min(batch_size, 5)

    started = time.time()
    setup_logging(args.verbose)
    log_separator(
        f"Nutrixa price agent | dry-run={dry_run} | batch={batch_size} | "
        f"workers={args.workers} | offline={args.offline}"
    )

    catalog = load_catalog()
    manifest = load_manifest()
    state = load_state()

    log.info(
        "Каталог: %d продуктов, %d блюд; manifest v%s; last_index=%s",
        len(catalog["ingredients"]), len(catalog["dishes"]), manifest.get("version"),
        state.get("last_index"),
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

    # 2. Пачка продуктов по ротации
    targets, start_index, total = select_targets(
        [i for i in catalog["ingredients"] if isinstance(i, dict)], state, batch_size, only,
    )

    # Базовая стартовая цена для каждого продукта (потолок роста +35%)
    initial_prices: Dict[str, Any] = state.setdefault("initialPrices", {})
    snapshot_added = 0
    for item in catalog["ingredients"]:
        if not isinstance(item, dict):
            continue
        item_id = str(item.get("id") or "")
        price = as_float(item.get("avgPricePerKg"))
        if item_id and price and item_id not in initial_prices:
            initial_prices[item_id] = price
            snapshot_added += 1
    if snapshot_added:
        log.info(
            "%s стартовые цены (initial_price) для %d продуктов — потолок роста +%.0f%%",
            "[dry-run] зафиксировал бы" if dry_run else "Зафиксированы",
            snapshot_added, MAX_GROWTH_FROM_INITIAL * 100,
        )

    if only:
        found_names = [str(item.get("name")) for item in targets]
        log.info("Режим --only: выбрано %d продуктов — %s", len(targets), ", ".join(found_names) or "нет совпадений")
        missing = [
            query for query in only
            if not any(_query_matches_item(query, item) for item in targets)
        ]
        if missing:
            log.warning("Не найдены в каталоге: %s", ", ".join(missing))
    elif targets:
        last_position = (start_index + len(targets) - 1) % total + 1
        log.info(
            "Ротация: продукты %d–%d из %d (стартовый индекс %d)",
            start_index + 1, last_position, total, start_index,
        )

    # 3. Международные цены: курсы, ППС, структура prices
    log.info("Подготовка международных цен (RU, US, EU, UK, KZ, BY)…")
    intl = InternationalPrices(HttpClient())
    if not args.offline:
        intl.refresh()
    else:
        intl.fx = dict(FX_FALLBACK)
        intl.indices = dict(PPP_FALLBACK_INDEX)
    intl.recompute_indices(catalog)
    prices_added = ensure_regional_prices(catalog, intl)
    if prices_added:
        log.info(
            "%s объект prices для %d продуктов",
            "[dry-run] добавил бы" if dry_run else "Добавлен",
            prices_added,
        )

    # 4. Цены RU
    resolver = PriceResolver(offline=args.offline)
    resolver.probe()
    stats = update_prices(
        catalog, resolver, state, targets,
        index_fallback=not args.no_index,
        dry_run=dry_run,
        workers=max(1, args.workers),
        offline=args.offline,
        intl=intl,
    )

    log_separator(
        "Итог: проверено %d, изменено %d (из них ограничено ±15%%: %d, потолком +35%%: %d, индексация: %d), без изменений %d"
        % (stats["checked"], stats["updated"], stats["clamped"], stats["capped_total"],
           stats["indexed"], stats["kept"])
    )
    if resolver.hits:
        log.info("Источники цен: %s", ", ".join(f"{k}: {v}" for k, v in resolver.hits.items()))
    if resolver.requests_made and not resolver.hits and not args.offline:
        log.warning(
            "Ни один источник не вернул цену — применена плавная микро-индексация, "
            "данные каталога не повреждены"
        )
    regional_updates = {region: count for region, count in stats["regions_updated"].items() if count}
    if regional_updates:
        log.info(
            "Региональные цены обновлены: %s",
            ", ".join(f"{region}: {count}" for region, count in sorted(regional_updates.items())),
        )
    if stats["regions_clamped"]:
        log.info(
            "Регионы, ограниченные ±15%%: %s",
            ", ".join(f"{region}: {count}" for region, count in sorted(stats["regions_clamped"].items())),
        )

    catalog_changed = bool(
        stats["updated"]
        or regional_updates
        or prices_added
        or incoming["ingredients_added"]
        or incoming["dishes_added"]
    )
    counts_changed = (
        len(catalog["ingredients"]) != int(manifest.get("ingredientsCount") or 0)
        or len(catalog["dishes"]) != int(manifest.get("dishesCount") or 0)
    )

    if dry_run:
        for change in stats["changes"]:
            log.info(
                "[dry-run] изменилось бы: %s — %.2f → %.2f ₽/кг (%s)",
                change["name"], change["old"], change["new"], change["source"],
            )
        if stats.get("sample"):
            sample_name, sample_prices = stats["sample"]
            log.info(
                "[dry-run] пример prices для «%s»: %s",
                sample_name, json.dumps(sample_prices, ensure_ascii=False),
            )
        log.info("[dry-run] файлы не записаны, git не тронут, manifest не изменён")
        log.info("[dry-run] длительность: %.1f с", time.time() - started)
        return 0

    # 4. Ротация: следующий запуск начнёт со следующего продукта
    if only:
        log.info("Ротация не сдвигается: запуск был с --only")
    else:
        state["last_index"] = (start_index + len(targets)) % total if total else 0
        log.info("Следующий запуск начнётся с индекса last_index=%s", state["last_index"])
    state["lastRunAt"] = utc_now_iso()

    if not catalog_changed and not counts_changed:
        log.info("Изменений нет — manifest и git не требуются")
        save_json(STATE_PATH, state)
        log.info("Длительность: %.1f с", time.time() - started)
        return 0

    # 5. Сохранение каталога и manifest
    save_json(CATALOG_PATH, catalog)
    new_manifest = build_manifest(manifest, catalog, bump=True)
    save_json(MANIFEST_PATH, new_manifest)
    save_json(STATE_PATH, state)
    log.info(
        "manifest обновлён: v%s → v%s, продуктов %d, блюд %d, updatedAt %s",
        manifest.get("version"), new_manifest["version"],
        new_manifest["ingredientsCount"], new_manifest["dishesCount"], new_manifest["updatedAt"],
    )

    # 6. Git
    if args.no_git:
        log.info("git пропущен (--no-git)")
        log.info("Длительность: %.1f с", time.time() - started)
        return 0
    ok = commit_and_push(int(new_manifest["version"]), push=not args.no_push)
    if not ok:
        log.warning("Публикация не завершена — данные сохранены локально, повторный запуск дозапушит изменения")
        return 1
    log.info("Готово: каталог v%s опубликован за %.1f с", new_manifest["version"], time.time() - started)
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
