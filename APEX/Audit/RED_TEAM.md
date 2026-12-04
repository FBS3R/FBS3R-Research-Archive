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

## Round 8

Auditor: red-team subagent, 2026-12-04. Scope: APEX-TRN-UNIV, APEX-TRN-UNIV-PAR, APEX-TRN-UNIV-KCM, APEX-TRN-UNIV-DEG, APEX-AKLT-4, APEX-AKLT-5, APEX-PXP-11, APEX-ARC-W091c, W085c, W083c, W087c. No Lean file and no git state was modified.

### Mechanical checks
* `lake env lean` (one file at a time) exits 0 with no errors on: UniversalCore, UniversalWalks, Universal, UniversalExamples, UniversalParity, UniversalKCM, UniversalDegree, GroundSpace, GapKnabe, GapRing, ChainEGFLiteral, W091c, W085c, W083c, W087c. All take 3–13 s, except GapKnabe at 207 s, probably because other processes were using the machine.
* I ran `#print axioms` from a scratch file that imports the modules (`/tmp/claude-0/redteam8/Ax.lean` and `Ax2.lean`). It covers all 81 registry-listed theorems of the 11 entries, and every one gives `[propext, Classical.choice, Quot.sound]`. A grep finds no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `unsafe`. The `decide +kernel` calls are only small table checks: `M6_eq`, the 3-state, FA and East examples, and `recurrence_upto_15`.
* **Process deviation (all 18 files):** no file ends with the `#print axioms` lines that the round-7 rule asks for. The axioms are clean, so I am not withholding acceptance over this, but the lines should be put back.
* Two new files appeared during the audit and were **not reviewed**: `APEX/AKLT/GapPeriodic.lean` and `APEX/PXP/ChainEGFAll.lean`.

### Independent numerics (Python, scripts in /tmp/claude-0/redteam8/)
* **Universal theorem (`univ3.py`).** Test automaton: Q = {0,1,2}, a non-symmetric and non-reflexive R (pairs (0,0), (1,2), (2,2) forbidden), and an asymmetric H = {0→1, 1→2, 2→0, 1→0}. Here det(1−zT0) = 1 − z − 2z². I computed Tr A_n^k for n ≤ 12 and k = 3, 4, 5, for both chain and ring. The series times det^(⌊k/2⌋+1) gives a polynomial each time:
  * chain, k=3 (traces 0,3,3,6,12,…): product = 3z − 3z² − 9z³ + 3z⁴ + 6z⁵, then zeros;
  * chain, k=4: degree 7; chain, k=5: degree 8; ring, k=4: degree 8.
  * Odd moments are nonzero on the chain, because H has a directed 3-cycle. All degrees are within the APEX-TRN-UNIV-DEG bound of 14 (or 9 for k=3).
* **KCM (`kcm.py`).** I reproduced FA chain n=3 Tr A² = 14 and East ring n=4 Tr A² = 32. For FA chain, FA ring and East ring at k = 2 and 4, the series times (1−2z)^(k/2+1) is a polynomial.
* **AKLT (`aklt.py`).** I checked P₂ = (2 + 3SS + SS²)/6: it is idempotent and has rank 5, and SS equals the true S·S with S± = √2 T±.
  * Open chain, L = 2..6: the zero-energy space has dimension 4 for every L.
  * 4-site block gap: 0.44896 ≥ 2/5.
  * Ring gap: N=5: 0.454, N=6: 0.348, N=7: 0.402, all ≥ 1/10. N=4 gives 0.333, which is outside the theorem's scope.
  * Ring kernel dimension is 1 for N = 4..7.
* **PXP chain EGF (`egf.py`).** The W-triangle gives c_m = 2m·u_m = 2, 4, 36, 568, 14560, 546492, 28289184, 1930982576, 168054225408, 18162775533620. These equal the coefficients (2m)!·[s^{2m}] of 2s·sinh(s/2)cos(s/2)/(cosh(s/2)cos(s/2) − sinh(s/2)sin(s/2)) for m ≤ 10 (sympy).
  * The recurrence `recurrenceHolds` holds for m ≤ 15.
  * It is not vacuous: it fixes u uniquely (the j=0 term has coefficient 2^{m−1}), and changing u₅ by 1 makes it fail from m=5 on.

### Verdicts

**APEX-TRN-UNIV — ACCEPT.**
* `chainMat`/`ringMat` = `adjMat H (LegChain/LegRing R)`. Two configurations are adjacent only if they differ at exactly one site and that change is an H-move. Both configurations are legal because the matrix is indexed by legal configurations only. So this is exactly single-site move dynamics restricted by legality, as the docstring and scope say. The ring wraps around through `finRotate`.
* `chain_rational`/`ring_rational` state ∃P, (Σₙ Tr A_n^k zⁿ)·(charpolyRev T0)^(k/2+1) = P for every k ≥ 1, with no other hypotheses. This matches the registry.
* Minor notes, none affecting correctness:
  * H need not be symmetric, so A_n can be the adjacency matrix of a directed graph. The theorem still holds; for a Hamiltonian reading, take H symmetric.
  * The ring conventions for n = 1 (R(x₀,x₀)) and n = 2 (a double bond) are degenerate but harmless.
  * `odd_moment_ne_zero` actually states that the trace equals 6.
  * The scope correctly says the result is divisibility only.

**APEX-TRN-UNIV-PAR — ACCEPT.** The parity argument is general: any relation whose steps flip a ZMod 2 parity has no closed walks of odd length. The hypothesis on H (a 2-colouring c with H a b → c a ≠ c b) is honest and not vacuous; PXP satisfies it, and the 3-cycle example shows it is necessary.

**APEX-TRN-UNIV-KCM — ACCEPT.**
* `KAdj` requires a single-site H-move allowed by `C l a b r`, where l and r are the neighbour values at the time of the move (they do not change during a single-site move). Boundaries are `none` on the chain and wrap-around on the ring.
* The kernel examples agree with my independent Python.
* Caveat: in the ring with n = 1 a site is its own left and right neighbour, and with n = 2 its two neighbours are the same site. These are conventions and only affect finitely many coefficients.

**APEX-TRN-UNIV-DEG — ACCEPT.** The bound deg P ≤ (|Q|+2)⌊k/2⌋ + |Q| + 1 is stated with ∃P and both conjuncts together. It is consistent with the numerics, and its lack of sharpness is disclosed.

**APEX-AKLT-4 — ACCEPT.**
* `ground L = ker (H L)`, where `H L = Σ_{k<L−1} bondL k (k+1)` and `bond` applies P₂ on sites (k, k+1). `H_eq_zero_iff` proves ker H = the joint kernel of all bonds, and `finrank_joint_kernel` states that form directly.
* M6 = 6P₂ is the genuine spin-2 projector: it satisfies M6² = 6·M6 in the kernel and has rank 5 numerically.
* `finrank_ground` holds for every L ≥ 2, by induction on the length, not a finite check.
* Real coefficients; the complex dimension is the same because the operators are real.
* The novelty claim ("first machine-checked") cannot be verified by me.

**APEX-AKLT-5 — ACCEPT.**
* **Wrap-around bond:** `Hring N = Σ_{j : Fin N} bond j (j+1)` uses `Fin N` addition, so j = N−1 pairs with 0. `ring_ground` handles that bond explicitly (`bond_wrap`, using cyclicity of the trace).
* **Knabe hypotheses discharged honestly:**
  * Weights: w(j,k) = W(k−j) counts offset pairs in blocks {i, i+1, i+2}. `hw` (covering identity) and `hd` (r = 3) are proved by translation reindexing, not assumed.
  * Offset values: w = 3 on the diagonal, w = 2 for adjacent bonds (differences ±1), w = 1 for differences ±2, and 0 otherwise. This needs the offsets 0, ±1, ±2 to be distinct, which `offsets_ne` proves for N ≥ 5.
  * Commutation: non-adjacent distinct bonds act on disjoint site pairs, and `bond_comm` proves they commute.
  * Local gap: `local_gap` comes from an exact rational sum-of-squares certificate, 5‖G y‖² − 12⟨y, G y⟩ = Σ (77 weighted squares), checked by `ring`. This gives h₄² ≥ (2/5)·h₄; numerically Δ₄ = 0.449.
  * Constant: (3·2/5 − 1)/2 = 1/10.
* **`ring_spectrum` is not vacuous:**
  * Its hypotheses are ψ ≠ 0 with Hψ = Eψ. `ring_ground` provides a nonzero eigenvector with E = 0.
  * The proof uses the real inner product. Since H is real symmetric, all eigenvalues have real eigenvectors, so the restriction loses nothing.
* Scope is honest: N ≤ 4 is excluded, the periodic ground-space dimension is not proved (numerically 1), and 1/10 is not sharp.

**APEX-PXP-11 — ACCEPT_WITH_CAVEAT.**
* `cnt_eq_W` and `chainCount_eq_two_mul_u` hold for all m. `chainCount_values` (m = 4..12) and `recurrence_upto_15` are kernel computations.
* **The conjecture as recorded:** `git show HEAD~3:APEX/Audit/OPEN_PROBLEMS.json`, entry PXP-top-EGF, reads "sum #chains_m s^m/m! = 2s sinh(s/2)cos(s/2)/(cosh(s/2)cos(s/2)−sinh(s/2)sin(s/2))", with status CONJECTURE. `literal_conjecture_false` encodes exactly this:
  * the left side is `mk (chainCount m / m!)`;
  * the right side is numerator × (denominator)⁻¹, and the denominator has constant term 1.
  * It includes the m = 0 term, which only affects the s⁰ coefficient and is irrelevant to the s¹ argument.
* **Caveat:** this refutes a transcription error, not a mathematical conjecture. The right side is an even function of s, so any series in s^m/m! with c₁ = 2 differs from it at s¹. The registry and the current OPEN_PROBLEMS should present it as "recorded statement mis-transcribed; corrected form verified", which is mostly how it already reads.
* The corrected EGF for all m is only on paper or in sympy, and this is disclosed.

**APEX-ARC-W091c — ACCEPT_WITH_CAVEAT.**
* Eq. (107) (`moment_identity`) is proved in full generality for the Hopf-coordinate integral `S3int`. The Gram determinant, surjectivity and Vol = 2π² sanity checks are real.
* The area formula linking `S3int` to the true Riemannian measure is not formalised; this is disclosed.
* **The trace modelling does not make the no-go trivial, but it carries the physics.** The clause ∀F, F(m, ∫|p|²) = F(m, ∫|q|²) follows immediately from the two intensities being equal. The real mathematical content is the proved intensity identity, the shared curl shell (m+2) and the divisor inequivalence.
* The claim that every integrated time trace factors through (m, ∫|p|²) is a modelling assumption taken from the paper's proof, not proved. That is acceptable for an archive-exact-model entry and is disclosed in the scope.
* **Wording:** the registry says the "nodal sets … are inequivalent under every linear/Moebius map". Lean proves that the root divisors are inequivalent: there is no A and λ with q = λ·p∘A, including singular A. It also proves the nodal sets are {z₁=0} versus {z₁=0}∪{z₂=0} on ℂ², with q(1,0) = 0 ≠ p(1,0).
* It does not prove that the nodal sets are topologically inequivalent on S³ (one Hopf circle versus a Hopf link). Suggest rewording to "root divisors".

**APEX-ARC-W085c — ACCEPT_WITH_CAVEAT (model).**
* **The connection is justified, not assumed:**
  * ∇ = directional derivative + (c/2)·u×v is proved torsion-free (against the W087 structure equations) and metric-compatible along each frame direction. Metric compatibility along a general vector field follows by linearity.
  * `curl_eq_nabla` ties ∇ to the W087 curl.
  * `convection_identity` is a genuine identity.
* **The Leray modelling is faithful in the safe direction.** `Q_shell_zero` is stated for every linear P with P(grad f) = 0. That covers the true Leray projector, so the statement is stronger than needed.
* The hypothesis is also satisfied by P = 0, so it cannot certify that a non-trivial projector exists in the polynomial model. This is irrelevant to a universally quantified statement.
* **Caveats:**
  * Functions are polynomials on ℂ², not on S³ (the frame is tangent to S³). The shell is the polynomial-model shell, and its identification with E_{k,σ} is not formalised; this is disclosed.
  * The time-dependent "solution" is the scalar derivative (HasDerivAt) combined with the algebraic equation, not a PDE statement in a function space.
  * The forced formula is not done; this is disclosed.

**APEX-ARC-W083c — ACCEPT_WITH_CAVEAT (partial).**
* The two-shell part is honest. Given the model b_j = a·sin^L(d_j/R)·x, the relation b₂ = g·b₁ is immediate. The real content is `fk_strictAnti`, `fk_surj` and `radius_existsUnique`, which are correct, with the domain R > d₂/π matching the condition x < π/κ.
* **The registry statement overstates two points:**
  * `layer_upper` bounds the layer norm of one explicit test profile (sin θ)^ℓ(cos θ − cos χ₀)^k by ε^{2k}·∫w. It is not an upper bound on the eigenvalue λ_{ℓk}(ε); that would need a min–max argument over a k-dimensional test space and a normalisation that does not depend on ε.
  * `thin_multiplicity` is only the arithmetic identity Σ_{ℓ ≤ L−k}(2ℓ+1) = (L−k+1)². It does not prove that the spectrum has this multiplicity.
* Suggested rewording: "Rayleigh-numerator bound O(ε^{2k}) for the test profiles; multiplicity count identity".
* Injectivity (`layer_injective`) is a genuine result under weak hypotheses on the weight.

**APEX-ARC-W087c — ACCEPT (partial, honestly labelled).**
* `ansatz_curl_iff` is an exact equivalence for arbitrary f. `finrank_chiral` = m+1 is proved via `Sym`, and the claim that C_m lies in the m+2 shell is proved.
* `ansatz_not_polynomial_converse` correctly shows that the converse can only hold on S³: |z|²p satisfies the eigen-conditions but is not holomorphic.
* Not done, and disclosed: the converse itself, and the dimension (m+1)(m+3) (B9).

### Summary
| Result | Verdict |
|---|---|
| APEX-TRN-UNIV | ACCEPT |
| APEX-TRN-UNIV-PAR | ACCEPT |
| APEX-TRN-UNIV-KCM | ACCEPT (n ≤ 2 ring conventions noted) |
| APEX-TRN-UNIV-DEG | ACCEPT |
| APEX-AKLT-4 | ACCEPT |
| APEX-AKLT-5 | ACCEPT |
| APEX-PXP-11 | ACCEPT_WITH_CAVEAT (literal refutation is of a typo) |
| APEX-ARC-W091c | ACCEPT_WITH_CAVEAT (trace dependence is a model input; "nodal sets" → "root divisors") |
| APEX-ARC-W085c | ACCEPT_WITH_CAVEAT (polynomial frame model; Leray by its defining property) |
| APEX-ARC-W083c | ACCEPT_WITH_CAVEAT (registry overstates "upper bounds" and "multiplicity") |
| APEX-ARC-W087c | ACCEPT |

No REJECT. Required follow-ups:
1. Restore the `#print axioms` footers in all 18 files.
2. Reword the W083c and W091c registry statements as indicated.
3. Review `GapPeriodic.lean` and `ChainEGFAll.lean` in the next round.

Integration note (round 8): the missing end-of-file `#print axioms` lines are by design — `integrate.sh` moves them into
`APEX/Lean/scripts/Axioms.lean`, which is the single gated list (ACCEPTED_THEOREMS.txt, ci_check). Registry wording for
W083c and W091c was corrected as recommended.
