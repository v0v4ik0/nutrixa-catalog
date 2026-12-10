# nutrixa-catalog

Публичный каталог продуктов и рецептов для Android-приложения «Нутрикс» (Nutrixa)
плюс автономный агент, который ежедневно актуализирует розничные цены в РФ.

## Файлы

| Файл | Назначение |
|------|------------|
| `nutrition_catalog.json` | Каталог: `ingredients` (продукты с БЖУ и `avgPricePerKg`) и `dishes` (рецепты) |
| `manifest.json` | Версия каталога, `updatedAt`, ссылка `catalogUrl`, счётчики записей — его читает приложение |
| `price_agent.py` | Агент: цены, импорт новых рецептов, manifest, git |
| `run_agent.bat` | Запуск агента из Планировщика заданий Windows |
| `incoming_recipes/` | Сюда кладутся новые продукты/рецепты (см. `incoming_recipes/README.md`) |
| `agent.log` | Подробный журнал работы агента (не публикуется) |

`manifest.json` размещён по адресу
`https://raw.githubusercontent.com/v0v4ik0/nutrixa-catalog/main/manifest.json` —
приложение проверяет версию и подтягивает `catalogUrl`.

## Запуск

```bat
python price_agent.py --dry-run      :: сухой прогон: 5 продуктов, без записи и без git
python price_agent.py                :: полный прогон: цены + импорт + commit + push
python price_agent.py --offline      :: без сети, только плавная индексация цен
python price_agent.py --limit 20 --no-push
```

Ключи: `--dry-run`, `--limit N`, `--offline`, `--no-index`, `--no-push`, `--no-git`, `--verbose`.

Зависимости: Python 3.9+. `requests` и `beautifulsoup4` — опциональные
(`pip install -r requirements.txt`); без них агент работает на стандартной
библиотеке и разбирает HTML регулярными выражениями.

### Планировщик заданий Windows

1. `Win+R` → `taskschd.msc` → «Создать задачу».
2. Действие: «Запуск программы» → `D:\android\NutrixaCatalog\run_agent.bat`.
3. «Рабочая папка»: `D:\android\NutrixaCatalog`.
4. Триггер: ежедневно, например в 06:00.

`run_agent.bat` сам переходит в свою директорию и передаёт аргументы в Python.

## Как обновляются цены

1. Для каждого продукта агент ищет цену в открытых поисковых сниппетах
   (DuckDuckGo, Bing, опционально свой источник через `NUTRIXA_PRICE_API`),
   с паузами 0.5 с и браузерным `User-Agent`.
2. Цена нормализуется к рублям за килограмм: «за 100 г» ×10, «за упаковку 400 г» ×2.5,
   «за шт» отбрасывается, неправдоподобные значения (вне 5…20000 ₽/кг) игнорируются.
3. Защита от аномалий: за один запуск цена не может измениться более чем на ±15%.
4. Если сеть недоступна или цены нет — применяется плавная микро-индексация
   (≤0.025% в сутки, не чаще раза в день на продукт), иначе цена остаётся прежней.
5. Изменения логируются в `agent.log`; при любом изменении `manifest.version`
   увеличивается на 1, обновляются `updatedAt` и счётчики, затем выполняется
   `git add nutrition_catalog.json manifest.json`,
   `git commit -m "Auto update catalog vN"` и `git push origin <branch>`.

## Новые продукты и рецепты

Файлы из `incoming_recipes/*.json` проверяются, добавляются без дубликатов по `id`
и удаляются. Некорректные файлы перемещаются в `incoming_recipes/failed/`.
Форматы описаны в `incoming_recipes/README.md`.
