# RED TEAM: независимая проверка PXP-результатов (раунд 1)

Проверку выполнял отдельный агент, который не писал доказательство и ничего не правил. Отчёт агента, 27.11.2026, кратко:

* **Целостность.** Все 6 модулей `APEX/PXP` перепроверены по отдельности (`lake env lean`): ошибок 0. `#print axioms` для
  `pxp_moment_rational`, `pxp_moment_residue`, `pxp_denominator_sharp`, `fourth_moment_gf`, `sixth_moment_gf` даёт только
  propext, Classical.choice, Quot.sound. Поиск по исходникам: нет sorry, admit, native_decide, axiom, unsafe, implemented_by, extern, opaque.
* **Определения.** `Legal` задаёт открытую цепочку. `Adj` (обе конфигурации допустимы и отличаются ровно в одном узле) совпадает
  с условием `P_{j−1}X_jP_{j+1}`. `M k n` — это буквально `Matrix.trace (adjMat n ^ k)`. Циклическое время `finRotate` встречается
  только во внутренней доказанной лемме. Крайние случаи: `A_0` — нулевая матрица 1×1, поэтому `M_{m,0}=0` (соглашение статьи); `Tr A_1² = 2`.
* **Непустота.** Значения, вычисленные ядром, совпадают с независимым Python-счётом агента: `Tr A_n²` для n = 0..4 равно 0, 2, 4, 10, 20;
  `Tr A_3⁴ = 42`; |Cfg 5| = 13. Матрица `adjMat` ненулевая, а `P` определяется однозначно, потому что `1−z−z²` обратим в `ℤ[[z]]`.
* **Ловушки.** Коэрсия Polynomial → PowerSeries — стандартный гомоморфизм колец. При m ≥ 1 вычитания `3m−2` и `2m−1` в ℕ корректны.
  Единственная гипотеза — m ≥ 1, как в статье. `pxp_denominator_sharp` верна для любого P, удовлетворяющего тождеству.
* **Сила границы.** Граница `3m−2` строже, чем `3m+2` в статье, и достигается при m = 1..4. Числитель при m = 4 совпадает с eq. (8th) статьи.

Вердикты:
1. `pxp_moment_rational` — ПРИНЯТО. Оговорка: точность границы (`deg P_m = 3m−2`) проверена только численно для m ≤ 4–5.
2. `pxp_moment_residue`, `pxp_denominator_sharp` — ПРИНЯТО.
3. `fourth_moment_gf`, `sixth_moment_gf` — ПРИНЯТО. Формула 8-го момента в Lean не формализована, она проверена только на Python.

## Раунд 3: независимый RED TEAM `Degree.lean` (27.11.2026, ревизия ca7daab)

Вердикт: **ACCEPT** (`APEX.PXP.pxp_numerator_natDegree`, `goodT_active`).

* `#print axioms`: только `propext`, `Classical.choice`, `Quot.sound`; в `Degree.lean` (333 строки) нет `sorry`, `admit`,
  `native_decide`, `axiom`, `unsafe`, `implemented_by`, `opaque`, `extern`.
* Сигнатура совпадает с заявлением; `M k n = trace(adjMat n ^ k)`, `adjMat` — куб Фибоначчи (строки без соседних единиц,
  смежность = отличие ровно в одном узле).
* `Special` не пуст: явный свидетель `β0 = ival(2m−2, 2m−1)`, `F = univ`; вычитания в ℕ (`3m−2`, `2j−2`, `2j−1`) защищены гипотезами.
* Независимая проверка на Python (точные числа замкнутых путей, n ≤ 18): степень 3m−2 и знак (−1)^{m−1} для m = 1..5;
  |старший коэффициент| = 2, 4, 36, 568, **14560** (m = 5 — новое значение, ещё не доказанное в Lean в общей форме).
* Оговорка (низкая): теорема условна по P; существование P даёт `pxp_moment_rational`.

## Раунд 4: независимый DISPROVER (27.11.2026, ревизия 4290944)

Проверено 8 модулей, 30 главных теорем; ни одна не опровергнута; ни одно утверждение не тривиализовано определениями.
Аксиомы у всех стандартные; гипотезы проверены на выполнимость (мера Дирака, x(t)=e^{−t}); Python-попытки опровержения
(Collatz n<20000, блокада r≤3 n<14, braid на 200 случайных комплексных точках, dim H_n при n≤8, ODE с кубическим A) — без контрпримеров.

| Модуль | Вердикт | Оговорка | Новизна |
|---|---|---|---|
| Collatz/BoundedCorrection, Collatz/Zeckendorf | ACCEPT | высота Цекендорфа ≈ log_φ n, по сути то же утверждение | KNOWN (фольклор), NEW_FORMALIZATION |
| Anyon/Braid2D | ACCEPT | только калибровка F=[[u,v],[v,−u]], диагональный R, вещественные u,v | KNOWN (Rowell–Stong–Wang и др.), NEW_FORMALIZATION |
| S3/Harmonic | ACCEPT-WITH-CAVEAT | над ℚ; `sphLap_of_harmonic` — только алгебраическое тождество, не спектр на S³ | KNOWN, NEW_FORMALIZATION |
| Spectral/PositiveRepresentation | ACCEPT-WITH-CAVEAT | только конечные меры (общий стилтьесовский случай не покрыт) | KNOWN, NEW_FORMALIZATION |
| Spectral/MixtureCumulants | ACCEPT | кумулянты порядка ≥ 3 не покрыты | KNOWN, NEW_FORMALIZATION |
| Analysis/ForcedEnergy | ACCEPT-WITH-CAVEAT | **решение предполагается дифференцируемым при всех t ∈ ℝ** (и назад во времени) — почти пусто для сильно диссипативных нелинейных A; исправление: локальная по времени версия (в работе) | KNOWN (энергетическая оценка), NEW_FORMALIZATION |
| Blockade/Count | ACCEPT | — | KNOWN (r=2: OEIS A000930), NEW_FORMALIZATION |

Вывод аудитора: все результаты раунда 4 — новые формализации известной или элементарной математики; новой математики среди них нет.

## Раунд 5: независимый DISPROVER (27.11.2026, ревизия 6282bb5)

| Модуль | Вердикт | Оговорка |
|---|---|---|
| Blockade/General/* (ConjGeneral для всех m, r) | ACCEPT | D_r приводим при r ≡ 4 (mod 6) (напр. 1−z−z⁵ = −(z²−z+1)(z³+z²−1)); «точный знаменатель» = следствие конгруэнции (z обратим по модулю каждого множителя ⇒ gcd(P, D_r) = 1), в Lean как отдельная теорема пока не сформулирован |
| PXP/ExplicitTenth | ACCEPT | таблицы создаются meta-командой через addDecl (данные), каждая перепроверяется ядром; поддельная таблица сломала бы доказательство |
| S3/Sphere | ACCEPT-WITH-CAVEAT | нет полноты гармоник в L², нет связи lapF с Mathlib `laplacian` |
| AKLT/Leakage | ACCEPT-WITH-CAVEAT | на синглетах N01=N23, N02=N13, N03=N12, поэтому 12 из 18 измерений ядра в интерпретации A — формальные избыточности; физичнее интерпретация B (ядро 19, образ 9) |

Численная проверка: brute-force для r ≤ 4, m ≤ 5: степени (2r+1)(m−1)+1 и старшие коэффициенты 2, −4, 36, −568, 14560 одинаковы для всех r.
Независимая рекурсия даёт Lc 6 = −546492 (новое значение, не проверено ядром). `#eval` Lean: Lc 1..3 = 2, −4, 36.
Новизна ConjGeneral: NEW_THEOREM_CANDIDATE (умеренная уверенность; поиск не исчерпывающий, нужна проверка специалистом).

## Round 5b — DISPROVER on the late round-5 modules (2026-11-28)

Scope: Quantum/{TraceNorm,CPTP,OrthogonalNoise,Contractivity}, Anyon/Fibonacci, Transfer/Nilpotent, Blockade/General/Exact,
Blockade/WeakLimit, Collatz/{StoppingTime,Cycles}, Analysis/IntegralEnergy; claims QI-1..4, ANY-2, TRN-1, BLK-9, BLK-10, COL-3, COL-4, NS-2.

* `#print axioms` on all 96 names: only propext / Classical.choice / Quot.sound. No forbidden tokens; `decide +kernel` only on
  Bool/ℕ/ℤ data and derived DecidableEq. Satisfiability instances compiled (`diamondDist_noisy_ideal_eq` at n = Fin 2, ι = Unit;
  `no_cancellation` at r = 4, m = 2).
* Independent Python checks: Fibonacci pentagon/hexagon (fail under perturbation, so not vacuous); blockade degree, Lc, gcd(P, D_r) = 1
  for (r,m) ∈ {(1,2),(2,2),(4,2),(10,2),(1,3),(4,3)}; Collatz counts k = 1..12, 7495 at k = 18, max Tt stopping time 183 below 2^20.
* Verdicts: **ACCEPT** QI-1, QI-2, QI-4, TRN-1, BLK-9, COL-3, NS-2; **ACCEPT_WITH_CAVEAT** QI-3 (state-input diamondDist, ancilla d,
  not identified with the standard ◇-norm), ANY-2 (Bonderson convention only up to R^{ab} = R^{ba}), BLK-10 (an immediate corollary of
  BLK-6; novelty relabelled COROLLARY_OF_BLK-6), COL-4 (requires 1 ≤ n). **REJECT: none.**
* Applied: registry wording fixes 1–7; stale "not proved" docstrings in OrthogonalNoise, CPTP and Gaussian updated (rebuild + gate OK, 287).

## Frontier round — DISPROVER on YM-1, SPC-4, COS-2, UNI-1 (2026-11-28)

* `#print axioms` on all 98 names: standard only; no forbidden tokens; probes confirm `corr` = Laplace transform, `G` = Stieltjes transform.
* sympy re-derivation of FLRW Christoffel/Ricci (file conventions): R_00 = −3ä/a, R_ij = (aä+2ȧ²)δ_ij, R = 6(ä/a+ȧ²/a²) — confirmed.
* Python: tanh sharpness to 1.4e-14 (2000 samples), no lower-bound violations; n(q_obs) = 291.936672; q(292)/q_obs = 1.062844 vs 1+π/50 = 1.062832
  (`Certificates/lambda_archive_numbers.py`, evidence only).
* Verdicts: **ACCEPT_WITH_CAVEAT** for all four (no rejections). Caveats: YM-1 counterexample is a scalar sequence, continuum convergence assumed;
  SPC-4 infimum = combination of two theorems, a ≥ 0, finitely-atomic matrix measures; COS-2 `integration_constant` is global in t (excludes Big-Bang FLRW),
  Λ ≥ 0 realised by vacuum only; UNI-1 non-injectivity Fin 3 → Fin 2 is dimensional, the content is `consistent_map_kills_eigenvector`.
* Applied: registry wording fixes; SPC-4 docstring sign fix (e^{a□}/(−□)); Python certificate added.

## Frontier II round (2026-11-28): independent DISPROVER/AUDITOR

Scope: YM-2 (BlockGap), YM-3 (ZNGauge2D), YM-4 (AveragedPoincare), SPC-5 (Threshold), SPC-6 (ThresholdMatrix), SPC-7 (OSReconstruction), COS-3 (Selector), UNI-2 (Duhamel), UNI-3 (GKSLCoarse), QG-1 (BRST).
Integrity: `#print axioms` on all 177 registry-listed names → standard axioms only (`QG.BRST.H0_CE`: `[propext, Quot.sound]`). No sorry/admit/native_decide/axiom/unsafe/implemented_by/opaque. AXIOM_REPORT regenerated (633 lines, 0 non-standard).
Independence caveat: YM-2 and YM-3 were audited by the agent that wrote them (self-audit); a second reviewer is recommended.

| ID | Verdict | Caveat (wording fixed in APEX_RESULTS.json) |
|---|---|---|
| YM-2 | ACCEPT_WITH_CAVEAT | sharpness only for the scalar 2×2 model; transfer bound is one-step (Tⁿ needs symmetric T) |
| YM-3 | ACCEPT_WITH_CAVEAT | only the zero-charge sector; Δ = −log ρ convention at ρ = 0; open-BC lemma stated on functions of link variables |
| YM-4 | ACCEPT_WITH_CAVEAT | "uniform in a" requires ϖ independent of n (BP along the tuning — open); non-vacuity example is degenerate (K = P_Ω); classical core |
| SPC-5 | ACCEPT | strictness needs x < y |
| SPC-6 | ACCEPT_WITH_CAVEAT | **finding:** D + D′ = log((x+s₀)/(y+s₀)) ≤ 0, so the a < 0 non-sharpness only fires where tanh(D/2) < 0 (trivially unattainable); sharpness of a positive tanh(D/2) for a < 0 is open |
| SPC-7 | ACCEPT_WITH_CAVEAT | Ω arbitrary (stronger than stated); non-vacuity instance V = ℝ², S = diag(1, e^{−Δ}) checked in scratch |
| COS-3 | ACCEPT | `nogo_group` needs only "no common fixed point" |
| UNI-2 | ACCEPT | classical Duhamel, honestly labelled |
| UNI-3 | ACCEPT_WITH_CAVEAT | 2√2|g| is the exact HS norm of the defect and the infimum over all coarse T (numerical SVD); Lean proves ≤ 2√2|g| and ≥ 2|g| |
| QG-1 | ACCEPT_WITH_CAVEAT | the E₁₂, E₂₁ example is a non-closed generating set of sl(2), not an open algebra in the BV sense |

No module rejected; nothing disproved.

Second independent review of YM-2/YM-3 (2026-11-28): YM-2 ACCEPT. YM-3 ACCEPT_WITH_CAVEAT: the temporal-gauge kernel is the correct one (not tautological), ŵ ≥ 0 and ρ < 1 are non-trivial; but the L-uniform sharp gap lives on the full temporal-gauge space — the sharpness witness is a charged single-link state; in the gauge-invariant sector the statement is empty (open BC) or the holonomy states have eigenvalues λ(q)^L (periodic BC). Registry wording fixed accordingly.

## Round 7 (2026-11-30): audit of the archive-closure modules

AUDITOR verdicts: 5 ACCEPT (W038b, W084b, W058, S3-3, AKLT-3), 9 ACCEPT_WITH_CAVEAT, 0 REJECT. All 123 names re-checked on fresh oleans: only propext, Classical.choice, Quot.sound.

| id | verdict | action |
|---|---|---|
| APEX-ARC-W038b | ACCEPT | — |
| APEX-ARC-W047b | ACCEPT_WITH_CAVEAT | witnesses (eta=q=1) are not admissible kernels 0<=K<=I (kernel-checked probe); W047#3 set back to OPEN/PARTIAL until admissible witnesses are proved |
| APEX-ARC-W081b | ACCEPT_WITH_CAVEAT | r = 0 counterexample refutes only the plan wording; the paper assumes r >= 1 |
| APEX-ARC-W083b | ACCEPT_WITH_CAVEAT | q = L+1 counterexample refutes only the plan's truncated subtraction; paper not refuted |
| APEX-ARC-W084b | ACCEPT | — |
| APEX-ARC-W058 | ACCEPT | — |
| APEX-ARC-W076 | ACCEPT_WITH_CAVEAT | orbit space identified as a set (complete invariant), no topology |
| APEX-ARC-W092 | ACCEPT_WITH_CAVEAT | registry scope corrected (converse is proved); eta > 0 not derived |
| APEX-ARC-W093 | ACCEPT_WITH_CAVEAT | Thm 6 rank formalised via determinants; Cor. 10-11 not done |
| APEX-ARC-W059 | ACCEPT_WITH_CAVEAT | fibre no-go refuted for literal sup|mu| bound; holds under the geometric reading (new lemma W059b.fibre_geometric_bound) |
| APEX-ARC-W024 | ACCEPT_WITH_CAVEAT | B' (Cesaro) equivalent to Collatz; A' formalised by its conclusion |
| APEX-ARC-W087 | ACCEPT_WITH_CAVEAT | frame model; Riemannian identification not formalised |
| APEX-S3-3 | ACCEPT | — |
| APEX-AKLT-3 | ACCEPT | — |
