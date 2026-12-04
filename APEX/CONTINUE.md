# CONTINUE — как продолжить FBS3R–APEX

Последнее состояние: Frontier II (28.11.2026, 727 целей), ветка `research/fbs3r-apex`, черновой PR #3 (не сливать в main автоматически).
Состояние по 27 направлениям — `MISSION_STATE.json`; покрытие 14 обязательств раунда 5 и карта зависимостей — `COVERAGE.md`
(генерируется `python3 Audit/mk_coverage.py`); результаты — `Audit/APEX_RESULTS.json` / `Audit/APEX_CLAIMS.jsonl`;
реестр принятых теорем — `Audit/ACCEPTED_THEOREMS.txt` (434 цели на момент записи).

## Быстрый старт
1. Lean 4.36.0 + Mathlib v4.36.0; кэш Mathlib в контейнере закрыт → `import Mathlib` целиком недоступен, только точечные импорты.
   В GitHub Actions кэш работает.
2. `cd APEX/Lean && lake build && cd ../.. && bash APEX/ci_check.sh` → `OK: N registered targets, standard axioms only, sources clean`.
   Новая теорема принимается, только если её имя есть и в `scripts/Axioms.lean`, и в `Audit/ACCEPTED_THEOREMS.txt`.
3. `python3 -I APEX/tests/test_cert_check.py` — отрицательные тесты гейта.
4. Сертификаты: `pxp_verify.py 15 4`, `blockade_verify.py 16 2`, `m8_walks.py`, `aklt_cert.py`.
5. Память: 15 ГБ на всё; не более 3–4 одновременных процессов Lean, `lake env lean -M 6000`. `Collatz/StoppingTime` ≈ 2–3 мин, ≈ 3.3 ГБ.

## Сделано в раунде 5
* 10-й момент PXP; `ConjGeneral` для всех m, r (`Blockade/General/*`); точная асимптотика и гауссовы моменты; спектральные меры:
  моменты, полиномы, плотность; AKLT (обе интерпретации); S³ спектр; квантовые каналы (следовая норма, Kraus, CP, нижняя оценка ◇);
  Коллатц: лемма Терраса и сертификаты mod 2^18 (KNOWN_RESULT, не доказательство гипотезы). DISPROVER раунда 5 — `Audit/RED_TEAM.md`.

## Также сделано в раунде 5 (поздние модули)
WeakLimit (слабая сходимость), Quantum/Contractivity (точное diamondDist), Anyon/Fibonacci, Transfer/Nilpotent, Blockade/General/Exact,
Collatz/Cycles, Analysis/IntegralEnergy, S3/Hopf, Spectral/Prony; аудит архива `Audit/ARCHIVE_AUDIT.md`; DISPROVER 5b без отказов.

## Фундаментальный этап (28.11.2026)
* YM: `YM/SpectralGap.lean` (абстрактный слой щели) и `External/YM_AUDIT.md` + `External/EXTERNAL_THEOREMS.jsonl`; внешние проекты клонируются
  по фиксированным коммитам в `.github/workflows/ym-repro.yml` (4Y-M — пересобран OK; OpenAI-YM-20261028 — сборка возобновляемая, кэш `ym1028-build-*`;
  перезапуск workflow_dispatch продолжает сборку). Недостающее неравенство λ₂(T_a) ≤ e^{−aΔ} — OPEN.
* QG: `Spectral/Strengthened.lean` (tanh-оценка, бесконечные меры, матричная версия). Λ: `Cosmology/LambdaUnderdetermination.lean`.
  Единый закон: `Unified/Consistency.lean`. Статья: `Manuscripts/2026_11_28_Fundamental_Frontier_Obstructions_Lean4.pdf`.
* Веб (arxiv, hexagonmath) из контейнера через curl закрыт; доступен через web-fetch агента. GitHub-клоны публичных репо работают.

## Frontier II (28.11.2026)
* YM: BlockGap (YM-2), ZNGauge2D (YM-3), AveragedPoincare (YM-4), FiniteSpeed (YM-5, Лемма 63 доказана), OSReconstruction (SPC-7).
  OpenAI-YM-20261028 CERTIFIED (run 46163894420). 1104 — возобновляемая сборка, кэш `ym1104-build-*`, перезапуск workflow_dispatch.
  Недостающее: BP₀(n_N,ϖ) вдоль тюнинга + спины SU(N) + (i)–(iii) в `External/YM_AUDIT.md` §8.
* QG: Threshold (SPC-5), ThresholdMatrix (SPC-6), BRST (QG-1). Λ: Cosmology/Selector (COS-3), `Cosmology_Provenance/`.
* Единый закон: Unified/Duhamel, GKSLCoarse, Emergence. QI-5 Diamond. PXP-8 TopCoefficient, PXP-9 Field. ANY-3 Universality.
* Архив: `APEX/Archive/W*.lean` (13 модулей), `Audit/Closure/` (план закрытия, распространение опровержений, исправленные редакции;
  `python3 Audit/Closure/gen_closure.py`). Сейчас 61 OPEN, 10 DISPROVED.
* Реестры: `python3 Audit/sync_registries.py --axioms <вывод lake env lean scripts/Axioms.lean>`.
* Статья: `Manuscripts/2026_11_28_Frontier_II_Constructive_Closure_Lean4.pdf`.

## Раунд 7 (30.11.2026) — недостающие доказательства
- Закрыто EXACT (18 архивных утверждений): W038#2, W047#3, W081#0/1, W084#0, W083#0/2, W058#2, W076#2, W092#1, W093#2, W024#4, W087#0, W098#2, W100#3, W097#3, W075#2 (Thms VI.1–VI.9, VI.12), W085#3 (модель оболочки).
- Опровергнуто: W059#2 (fibre no-go при буквальном sup|μ|; геометрическая версия доказана в W059b).
- Новое: APEX-S3-3 (гармоническая плотность S³), APEX-AKLT-3 (основные состояния, dim ≥ 4), APEX-PXP-10 (правило чётности).
- Оговорки: W100b по модулю Watrous 3.46; W087/W083b/W085 — модельные; W075: VI.10, VI.13 не сделаны; S³ без L²-ортогональности; AKLT: dim=4 и щель открыты.
- 945 целей, ARCHIVE_AUDIT: KERNEL_PROVED 114, OPEN 42, DISPROVED 11.
- YM 1104: сборка доходит до 25907/26058, затем GitHub теряет раннер; нужен больший или self-hosted раннер.

## Раунд 8 (04.12.2026)
- Новый репозиторий FBS3R/FBS3R-Research-Archive (ветка по умолчанию research/fbs3r-apex); старый архив хранит только main с публикациями.
- APEX-TRN-UNIV(+PAR/KCM/DEG): универсальная рациональность Σ Tr A_n^k z^n для любых конечных автоматов ограничений и КСМ (FA, East), цепь и кольцо, все k; нечётные моменты = 0 для двудольных H; оценка степени (не точная).
- APEX-PXP-11/12: рекуррентность-треугольник для числа цепочек; исправленная EGF (s^{2m}/(2m)!) доказана для всех m; записанная версия s^m/m! опровергнута.
- APEX-AKLT-4/5/6: основное пространство открытой цепи = 4, кольца = 1; равномерная щель ≥ 1/10 для всех N ≥ 3 (≥ 1/5 при N ∈ {3,4}, N ≥ 7).
- Архив: W091#2, W085#0 точно (модель); W083#1, W087#1 частично. Red team: 0 REJECT.
- Дальше: асимптотика c_m (корень cos s·cosh s = −1), точная константа щели AKLT, точный знаменатель универсального автомата.

## Следующие шаги
1. S³: L²-полнота гармоник, формы Ходжа, оператор Дирака, Максвелл (нужны модули Mathlib, не собранные локально — проверять в CI).
2. ◇: общие CPTP-каналы (для шумовой модели архива сделано, QI-5).
3. PXP/блокада: замкнутая формула Lc(m); Lc(6) ядром (≈1 ч, чанки).
4. Закон переноса: условия несокращения доминирующего полюса; PXP с полем — сделано (PXP-9), остаются резкость dz(k) и периодические поля.
6. YM: BP₀ для меры Вильсона; FLW-плотность для анионов; AKLT; EGF цепочек PXP.
5. Янг–Миллс, квантовая гравитация, Λ, единый закон, каталог открытых задач — открыты, честных теорем нет.
