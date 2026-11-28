import APEX.Quantum.Contractivity

open Matrix Polynomial
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# The standard diamond norm, and its exact value for the orthogonal-noise model

APEX-QI (`OrthogonalNoise`, `Contractivity`) proved `diamondDist E V₀ = 2(1 − (1 − ℓ)p_{i₀})`
for `diamondDist Φ Ψ = sup_ρ ‖(Φ⊗id_d)ρ − (Ψ⊗id_d)ρ‖₁`, a supremum over **density matrices** on
`ℂ^d ⊗ ℂ^d`. The standard diamond norm is a supremum over **all** operators `X` with `‖X‖₁ ≤ 1`.
That definition includes non-Hermitian `X`. Its identification with the density-input value was
not formalised before. This file closes that gap for the orthogonal-noise model, and it proves
the upper bound for every ancilla dimension.

## Definitions
* `stabNorm Δ k = sup { ‖(Δ ⊗ id_k)(X)‖₁ : X ∈ M(ℂ^d ⊗ ℂ^k), ‖X‖₁ ≤ 1 }`. The trace norm is
  APEX's `traceNorm`, `Σ √λ_i(XᴴX)`, which is defined for every square `X`.
* `diamondNormDist Φ Ψ = stabNorm (Φ − Ψ) d`. This is the standard (Kitaev/Watrous)
  diamond distance with an ancilla of the input dimension.

## Trace-norm tools (new)
* `traceNorm_reindex`, `traceNorm_conjTranspose`, `traceNorm_fromBlocks_diag`
  (`‖A ⊕ B‖₁ = ‖A‖₁ + ‖B‖₁`), `traceNorm_fromBlocks_anti` (`‖[[0,M],[Mᴴ,0]]‖₁ = 2‖M‖₁`). All of
  them go through the characteristic polynomial of `XᴴX`.
* `jordan_decomposition`: a Hermitian `X` equals `P − Q` with `P, Q ≥ 0` and
  `Re tr P + Re tr Q = ‖X‖₁`.

## Reduction theorem
* `traceNorm_ampliate_sub_le`: let `Φ, Ψ` be Kraus channels. Assume that for every ancilla `k`
  and every `A ≥ 0`, `‖(Φ⊗id_k − Ψ⊗id_k)A‖₁ ≤ c tr A`. Then `‖(Φ⊗id_k − Ψ⊗id_k)X‖₁ ≤ c ‖X‖₁`
  for every ancilla `k` and every operator `X`.
* The Hermitian case uses the Jordan decomposition and the triangle inequality.
* The general case uses the Hermitian dilation `anti X = [[0, X],[Xᴴ, 0]]` on the ancilla
  `k ⊕ k`. The facts used are `ampliate_anti`, which needs `Φ(Aᴴ) = Φ(A)ᴴ`, and
  `traceNorm_anti`.

## Results
* `stabNorm_le_two`, `diamondNormDist_le_two`: `‖Φ − Ψ‖◇ ≤ 2` for channels, and the same bound
  for every ancilla.
* `diamondDist_le_diamondNormDist`: the density-input value of APEX-QI is at most the standard
  diamond distance.
* `traceNorm_noisy_sub_ideal_le_general`: for every ancilla `k` and every `X`,
  `‖(E⊗id_k − V₀⊗id_k)X‖₁ ≤ 2(1 − (1 − ℓ)p_{i₀}) ‖X‖₁`. HS-orthogonality is not needed here.
* `stabNorm_noisy_ideal_le`: the same bound holds for the stabilised norm with every ancilla
  dimension `k`.
* **`diamondNormDist_noisy_ideal_eq`**: for HS-orthogonal unitaries,
  `‖E − V₀‖◇ = 2(1 − (1 − ℓ)p_{i₀})` in the standard sense. The lower bound is the existing
  maximally-entangled witness (`traceNorm_noisy_sub_ideal_maxEnt`).
  `diamondNormDist_eq_diamondDist_noisy` states that it agrees with `diamondDist`.

## Relation to the archive (FBS3R-W100, Thm 6.1, and claim 2 for the Fibonacci-anyon gate)
The audit marked these claims KERNEL_PROVED with one caveat: the `diamondDist` used was the
density-input version, and its identity with the standard ⋄-norm was not formalised. For the
noise model `E_{p,ℓ,U}` vs `V_U` of `OrthogonalNoise` (stochastic HS-orthogonal unitary noise
plus a leakage flag), that caveat is now removed. The value `2(1 − (1 − ℓ)p₀)` is the standard
diamond distance. Moreover, no ancilla of any dimension gives a larger value.

What "the ancilla does not help" means here: the ancilla dimension `d` already attains the
value, and larger ancillas give nothing more. It does **not** mean that ancilla-free inputs
attain it. That would be false in general: for uniform Pauli noise on a qubit with `ℓ = 0`,
`E` is completely depolarising, every single-system input gives `≤ 1`, while `2(1 − 1/4) = 3/2`.
That example is not formalised here.

## Not done
* The general theorem that ancilla dimension `d` suffices for arbitrary maps, i.e.
  `stabNorm Δ k ≤ stabNorm Δ d` for all `k` (Watrous Thm 3.46). It is proved here only for this
  model, by the explicit bound.
* FBS3R-W100#4 (telescoping/pre-composition) and FBS3R-W098#2 (detuning budget) are not
  addressed.
-/

namespace APEX.Quantum.Diamond

open APEX.Quantum

section TraceNormBlocks

/-- The trace norm as a function of the characteristic polynomial of `AᴴA`. -/
noncomputable def tnOf (q : Polynomial ℂ) : ℝ := (q.roots.map (fun z : ℂ => Real.sqrt z.re)).sum

theorem traceNorm_eq_tnOf {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    traceNorm A = tnOf (Aᴴ * A).charpoly := by
  unfold tnOf traceNorm
  rw [(isHermitian_conjTranspose_mul_self A).roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp [Function.comp_def, Finset.sum_map_val]

theorem tnOf_mul {p q : Polynomial ℂ} (hp : p.Monic) (hq : q.Monic) :
    tnOf (p * q) = tnOf p + tnOf q := by
  unfold tnOf
  rw [Polynomial.roots_mul (hp.mul hq).ne_zero, Multiset.map_add, Multiset.sum_add]

theorem traceNorm_reindex {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (e : n ≃ n') (A : Matrix n n ℂ) : traceNorm (reindex e e A) = traceNorm A := by
  have h : (reindex e e A)ᴴ * reindex e e A = reindex e e (Aᴴ * A) := by
    simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  rw [traceNorm_eq_tnOf, traceNorm_eq_tnOf, h, charpoly_reindex]

theorem traceNorm_fromBlocks_diag {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] (A : Matrix n n ℂ) (B : Matrix n' n' ℂ) :
    traceNorm (fromBlocks A 0 0 B) = traceNorm A + traceNorm B := by
  have h : (fromBlocks A 0 0 B)ᴴ * fromBlocks A 0 0 B = fromBlocks (Aᴴ * A) 0 0 (Bᴴ * B) := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp
  rw [traceNorm_eq_tnOf, h, charpoly_fromBlocks_zero₁₂, tnOf_mul (charpoly_monic _)
    (charpoly_monic _), ← traceNorm_eq_tnOf, ← traceNorm_eq_tnOf]

theorem traceNorm_conjTranspose {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    traceNorm Aᴴ = traceNorm A := by
  apply traceNorm_congr
  rw [conjTranspose_conjTranspose, charpoly_mul_comm]

/-- `‖[[0, M], [Mᴴ, 0]]‖₁ = 2 ‖M‖₁`. -/
theorem traceNorm_fromBlocks_anti {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    traceNorm (fromBlocks 0 M Mᴴ 0) = 2 * traceNorm M := by
  have h : (fromBlocks 0 M Mᴴ 0)ᴴ * fromBlocks 0 M Mᴴ 0 = fromBlocks (M * Mᴴ) 0 0 (Mᴴ * M) := by
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp
  rw [traceNorm_eq_tnOf, h, charpoly_fromBlocks_zero₁₂, tnOf_mul (charpoly_monic _)
    (charpoly_monic _), charpoly_mul_comm, ← traceNorm_eq_tnOf]
  ring


/-- **Jordan decomposition** with trace-norm bookkeeping: a Hermitian `X` is `P − Q` with
`P, Q ≥ 0` and `Re tr P + Re tr Q = ‖X‖₁`. -/
theorem jordan_decomposition {N : Type*} [Fintype N] [DecidableEq N] {X : Matrix N N ℂ}
    (hX : X.IsHermitian) : ∃ P Q : Matrix N N ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ X = P - Q ∧
      (trace P).re + (trace Q).re = traceNorm X := by
  set U : Matrix N N ℂ := (hX.eigenvectorUnitary : Matrix N N ℂ)
  have hu : star U * U = 1 := Unitary.coe_star_mul_self _
  set dp : N → ℂ := fun i => ((max (hX.eigenvalues i) 0 : ℝ) : ℂ)
  set dm : N → ℂ := fun i => ((max (-hX.eigenvalues i) 0 : ℝ) : ℂ)
  have hdp : (diagonal dp).PosSemidef := posSemidef_diagonal_iff.2 fun i => by
    simp only [dp]; exact_mod_cast le_max_right _ _
  have hdm : (diagonal dm).PosSemidef := posSemidef_diagonal_iff.2 fun i => by
    simp only [dm]; exact_mod_cast le_max_right _ _
  have htr : ∀ d : N → ℂ, trace (U * diagonal d * star U) = ∑ i, d i := by
    intro d; rw [trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, trace_diagonal]
  refine ⟨U * diagonal dp * star U, U * diagonal dm * star U, ?_, ?_, ?_, ?_⟩
  · simpa [star_eq_conjTranspose] using hdp.mul_mul_conjTranspose_same U
  · simpa [star_eq_conjTranspose] using hdm.mul_mul_conjTranspose_same U
  · conv_lhs => rw [hX.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    congr 3
    funext i
    simp only [dp, dm, Function.comp_apply, Pi.sub_apply]
    rw [← Complex.ofReal_sub]
    congr 1
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; exact (sub_zero _).symm
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; exact (by ring : hX.eigenvalues i = 0 - -hX.eigenvalues i)
  · rw [htr, htr, traceNorm_eq_sum_abs hX, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dp, dm, Complex.ofReal_re]
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h]

end TraceNormBlocks

section Ampliation
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem krausMap_conjTranspose {ι : Type*} [Fintype ι] (K : ι → Matrix m n ℂ) (A : Matrix n n ℂ) :
    krausMap K Aᴴ = (krausMap K A)ᴴ := by
  simp [krausMap, conjTranspose_sum, conjTranspose_mul, Matrix.mul_assoc]

theorem IsKrausChannel.map_conjTranspose {Φ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (A : Matrix n n ℂ) : Φ Aᴴ = (Φ A)ᴴ := by
  obtain ⟨ι, _, K, -, rfl⟩ := hΦ; exact krausMap_conjTranspose K A

theorem IsKrausChannel.map_zero' {Φ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ) :
    Φ 0 = 0 := by
  obtain ⟨ι, _, K, -, rfl⟩ := hΦ; simp [krausMap]

/-- The Hermitian dilation `[[0, M], [Mᴴ, 0]]`, with the doubling placed on the ancilla. -/
def anti {k : Type} [Fintype k] (M : Matrix (m × k) (m × k) ℂ) :
    Matrix (m × (k ⊕ k)) (m × (k ⊕ k)) ℂ :=
  reindex (Equiv.prodSumDistrib m k k).symm (Equiv.prodSumDistrib m k k).symm
    (fromBlocks 0 M Mᴴ 0)

variable {k : Type} [Fintype k] [DecidableEq k]

@[simp] theorem anti_inl_inr (M : Matrix (m × k) (m × k) ℂ) (x x' : m) (a b : k) :
    anti M (x, Sum.inl a) (x', Sum.inr b) = M (x, a) (x', b) := rfl
@[simp] theorem anti_inr_inl (M : Matrix (m × k) (m × k) ℂ) (x x' : m) (a b : k) :
    anti M (x, Sum.inr a) (x', Sum.inl b) = star (M (x', b) (x, a)) := rfl
@[simp] theorem anti_inl_inl (M : Matrix (m × k) (m × k) ℂ) (x x' : m) (a b : k) :
    anti M (x, Sum.inl a) (x', Sum.inl b) = 0 := rfl
@[simp] theorem anti_inr_inr (M : Matrix (m × k) (m × k) ℂ) (x x' : m) (a b : k) :
    anti M (x, Sum.inr a) (x', Sum.inr b) = 0 := rfl

theorem traceNorm_anti (M : Matrix (m × k) (m × k) ℂ) : traceNorm (anti M) = 2 * traceNorm M := by
  rw [anti, traceNorm_reindex, traceNorm_fromBlocks_anti]

theorem anti_isHermitian (M : Matrix (m × k) (m × k) ℂ) : (anti M).IsHermitian := by
  ext ⟨x, α⟩ ⟨x', β⟩
  rcases α with a | a <;> rcases β with b | b <;> simp

theorem anti_sub (M N : Matrix (m × k) (m × k) ℂ) : anti (M - N) = anti M - anti N := by
  ext ⟨x, α⟩ ⟨x', β⟩
  rcases α with a | a <;> rcases β with b | b <;> simp

theorem ampliate_anti {Φ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (M : Matrix (n × k) (n × k) ℂ) : ampliate Φ (k ⊕ k) (anti M) = anti (ampliate Φ k M) := by
  ext ⟨y, α⟩ ⟨y', β⟩
  rcases α with a | a <;> rcases β with b | b
  · simp only [ampliate, Matrix.of_apply, anti_inl_inl]
    have : (Matrix.of fun x x' : n => (0 : ℂ)) = 0 := rfl
    rw [this, IsKrausChannel.map_zero' hΦ]; rfl
  · simp only [ampliate, Matrix.of_apply, anti_inl_inr]
  · simp only [ampliate, Matrix.of_apply, anti_inr_inl]
    have : (Matrix.of fun x x' : n => star (M (x', b) (x, a))) =
        (Matrix.of fun x x' : n => M (x, b) (x', a))ᴴ := by ext; simp
    rw [this, IsKrausChannel.map_conjTranspose hΦ]; rfl
  · simp only [ampliate, Matrix.of_apply, anti_inr_inr]
    have : (Matrix.of fun x x' : n => (0 : ℂ)) = 0 := rfl
    rw [this, IsKrausChannel.map_zero' hΦ]; rfl

end Ampliation

section Reduction
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Reduction to positive inputs.** If `‖(Φ⊗id_k − Ψ⊗id_k)(A)‖₁ ≤ c · tr A` for every ancilla
`k` and every `A ≥ 0`, then `‖(Φ⊗id_k − Ψ⊗id_k)(X)‖₁ ≤ c ‖X‖₁` for every ancilla `k` and every
(not necessarily Hermitian) `X`. -/
theorem traceNorm_ampliate_sub_le {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) (c : ℝ)
    (hc : ∀ (k : Type) [Fintype k] [DecidableEq k] (A : Matrix (n × k) (n × k) ℂ), A.PosSemidef →
      traceNorm (ampliate Φ k A - ampliate Ψ k A) ≤ c * (trace A).re)
    (k : Type) [Fintype k] [DecidableEq k] (X : Matrix (n × k) (n × k) ℂ) :
    traceNorm (ampliate Φ k X - ampliate Ψ k X) ≤ c * traceNorm X := by
  -- Hermitian case, for an arbitrary ancilla
  have herm : ∀ (k : Type) [Fintype k] [DecidableEq k] (Y : Matrix (n × k) (n × k) ℂ),
      Y.IsHermitian → traceNorm (ampliate Φ k Y - ampliate Ψ k Y) ≤ c * traceNorm Y := by
    intro k _ _ Y hY
    obtain ⟨P, Q, hP, hQ, rfl, htr⟩ := jordan_decomposition hY
    have e : ampliate Φ k (P - Q) - ampliate Ψ k (P - Q) =
        (ampliate Φ k P - ampliate Ψ k P) - (ampliate Φ k Q - ampliate Ψ k Q) := by
      rw [← (hΦ.tensorId (k := k)).map_sub, ← (hΨ.tensorId (k := k)).map_sub]; abel
    have hH : ∀ A : Matrix (n × k) (n × k) ℂ, A.PosSemidef →
        (ampliate Φ k A - ampliate Ψ k A).IsHermitian := fun A hA =>
      ((hΦ.tensorId (k := k)).posSemidef_apply hA).1.sub ((hΨ.tensorId (k := k)).posSemidef_apply hA).1
    rw [e, ← htr, mul_add]
    exact (traceNorm_sub_le (hH P hP) (hH Q hQ)).trans (add_le_add (hc k P hP) (hc k Q hQ))
  -- general case via the Hermitian dilation on the ancilla `k ⊕ k`
  have h2 := herm (k ⊕ k) (anti X) (anti_isHermitian X)
  rw [ampliate_anti hΦ, ampliate_anti hΨ, ← anti_sub, traceNorm_anti, traceNorm_anti] at h2
  linarith

/-- For two channels, `‖(Φ⊗id − Ψ⊗id)(A)‖₁ ≤ 2 tr A` for `A ≥ 0`. -/
theorem traceNorm_ampliate_sub_le_two_trace {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ}
    (hΦ : IsKrausChannel Φ) (hΨ : IsKrausChannel Ψ) (k : Type) [Fintype k] [DecidableEq k]
    (A : Matrix (n × k) (n × k) ℂ) (hA : A.PosSemidef) :
    traceNorm (ampliate Φ k A - ampliate Ψ k A) ≤ 2 * (trace A).re := by
  have h1 := (hΦ.tensorId (k := k)).posSemidef_apply hA
  have h2 := (hΨ.tensorId (k := k)).posSemidef_apply hA
  calc _ ≤ traceNorm (ampliate Φ k A) + traceNorm (ampliate Ψ k A) := traceNorm_sub_le h1.1 h2.1
    _ = 2 * (trace A).re := by
      rw [traceNorm_of_posSemidef h1, traceNorm_of_posSemidef h2,
        (hΦ.tensorId (k := k)).trace_apply, (hΨ.tensorId (k := k)).trace_apply]; ring

end Reduction

section DiamondNorm
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `‖Δ ⊗ id_k‖_{1→1}` : sup of `‖(Δ ⊗ id_k)(X)‖₁` over **all** operators `X` on `ℂ^n ⊗ ℂ^k`
with `‖X‖₁ ≤ 1` (not necessarily Hermitian or positive). -/
noncomputable def stabNorm (Δ : Matrix n n ℂ → Matrix m m ℂ) (k : Type) [Fintype k]
    [DecidableEq k] : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix (n × k) (n × k) ℂ, traceNorm X ≤ 1 ∧ r = traceNorm (ampliate Δ k X)}

/-- The **standard diamond distance** `‖Φ − Ψ‖◇ = ‖(Φ − Ψ) ⊗ id_d‖_{1→1}` with an ancilla of
the input dimension `d` (Kitaev; Watrous, TQI Def. 3.43 / Thm 3.46). -/
noncomputable def diamondNormDist (Φ Ψ : Matrix n n ℂ → Matrix m m ℂ) : ℝ :=
  stabNorm (fun A => Φ A - Ψ A) n

theorem ampliate_sub (Φ Ψ : Matrix n n ℂ → Matrix m m ℂ) (k : Type) (X : Matrix (n × k) (n × k) ℂ) :
    ampliate (fun A => Φ A - Ψ A) k X = ampliate Φ k X - ampliate Ψ k X := by
  ext P Q; simp [ampliate]

theorem stabNorm_le {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} {c : ℝ} (k : Type) [Fintype k]
    [DecidableEq k] (hc : ∀ X : Matrix (n × k) (n × k) ℂ,
      traceNorm (ampliate Φ k X - ampliate Ψ k X) ≤ c * traceNorm X) (hc0 : 0 ≤ c) :
    stabNorm (fun A => Φ A - Ψ A) k ≤ c := by
  refine csSup_le ⟨_, 0, by simp [(traceNorm_eq_zero_iff (0 : Matrix (n × k) (n × k) ℂ)).2 rfl],
    rfl⟩ ?_
  rintro r ⟨X, hX, rfl⟩
  rw [ampliate_sub]
  exact (hc X).trans (by nlinarith [traceNorm_nonneg X])

theorem le_stabNorm {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} {c : ℝ} (k : Type) [Fintype k]
    [DecidableEq k] (hc : ∀ X : Matrix (n × k) (n × k) ℂ,
      traceNorm (ampliate Φ k X - ampliate Ψ k X) ≤ c * traceNorm X) (hc0 : 0 ≤ c)
    {X : Matrix (n × k) (n × k) ℂ} (hX : traceNorm X ≤ 1) :
    traceNorm (ampliate Φ k X - ampliate Ψ k X) ≤ stabNorm (fun A => Φ A - Ψ A) k := by
  refine le_csSup ⟨c, ?_⟩ ⟨X, hX, by rw [ampliate_sub]⟩
  rintro r ⟨Y, hY, rfl⟩
  rw [ampliate_sub]
  exact (hc Y).trans (by nlinarith [traceNorm_nonneg Y])

/-- **`‖Φ − Ψ‖◇ ≤ 2`** for channels, and in fact `‖(Φ − Ψ) ⊗ id_k‖_{1→1} ≤ 2` for every ancilla. -/
theorem stabNorm_le_two {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) (k : Type) [Fintype k] [DecidableEq k] :
    stabNorm (fun A => Φ A - Ψ A) k ≤ 2 :=
  stabNorm_le k (traceNorm_ampliate_sub_le hΦ hΨ 2
    (fun k _ _ A hA => traceNorm_ampliate_sub_le_two_trace hΦ hΨ k A hA) k) (by norm_num)

theorem diamondNormDist_le_two {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) : diamondNormDist Φ Ψ ≤ 2 := stabNorm_le_two hΦ hΨ n

/-- The density-input (`diamondDist`, APEX-QI) value is a lower bound for the standard
diamond distance. -/
theorem diamondDist_le_diamondNormDist [Nonempty n] {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ}
    (hΦ : IsKrausChannel Φ) (hΨ : IsKrausChannel Ψ) : diamondDist Φ Ψ ≤ diamondNormDist Φ Ψ := by
  refine csSup_le ⟨_, ketbra (omega n), ketbra_posSemidef _, by rw [trace_ketbra, omega_norm],
    rfl⟩ ?_
  rintro r ⟨σ, hσ, hσt, rfl⟩
  exact le_stabNorm n (traceNorm_ampliate_sub_le hΦ hΨ 2
    (fun k _ _ A hA => traceNorm_ampliate_sub_le_two_trace hΦ hΨ k A hA) n) (by norm_num)
    (le_of_eq (traceNorm_density hσ hσt))

end DiamondNorm

section Noise
variable {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Positive-input bound for the orthogonal-noise channel, any ancilla `k`, any `A ≥ 0`:
`‖(E ⊗ id_k)A − (V₀ ⊗ id_k)A‖₁ ≤ 2 (1 − (1 − ℓ) p_{i₀}) tr A`. -/
theorem traceNorm_noisy_sub_ideal_le_psd {U : ι → Matrix n n ℂ} (hU : ∀ i, U i ∈ unitaryGroup n ℂ)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (i₀ : ι) (k : Type) [Fintype k] [DecidableEq k] {ρ : Matrix (n × k) (n × k) ℂ}
    (hρ : ρ.PosSemidef) :
    traceNorm (ampliate (noisyChannel U p ℓ) k ρ - ampliate (idealChannel (U i₀)) k ρ) ≤
      2 * (1 - (1 - ℓ) * p i₀) * (trace ρ).re := by
  have hp1 : p i₀ ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ _)
  have ha0 : 0 ≤ (1 - ℓ) * p i₀ := mul_nonneg (by linarith) (hp i₀)
  have ha1 : (1 - ℓ) * p i₀ ≤ 1 := by nlinarith
  have hN := (noisyChannel_isKraus hU hp hsum hℓ0 hℓ1).tensorId (k := k)
  have hI := (idealChannel_isKraus (hU i₀)).tensorId (k := k)
  have hB := hI.posSemidef_apply hρ
  have tA := hN.trace_apply ρ
  have tB := hI.trace_apply ρ
  set A := ampliate (noisyChannel U p ℓ) k ρ with hAdef
  set B := ampliate (idealChannel (U i₀)) k ρ with hBdef
  set a : ℝ := (1 - ℓ) * p i₀ with ha
  set T : ι ⊕ n → Matrix ((n ⊕ Unit) × k) ((n ⊕ Unit) × k) ℂ := fun x =>
    (noiseKraus U p ℓ x ⊗ₖ (1 : Matrix k k ℂ)) * ρ *
      (noiseKraus U p ℓ x ⊗ₖ (1 : Matrix k k ℂ))ᴴ with hT
  have hAT : A = ∑ x, T x := by
    rw [hAdef, noisyChannel, ampliate_krausMap]; rfl
  have hTB : T (Sum.inl i₀) = (a : ℂ) • B := by
    rw [hBdef, idealChannel, ampliate_krausMap, krausMap, Fintype.sum_unique]
    simp only [hT, noiseKraus, Sum.elim_inl, smul_kronecker, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha0]
  have hD : (A - (a : ℂ) • B).PosSemidef := by
    rw [hAT, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Sum.inl i₀)), hTB, add_sub_cancel_left]
    exact posSemidef_sum _ fun x _ => hρ.mul_mul_conjTranspose_same _
  have hE : (((1 - a : ℝ) : ℂ) • B).PosSemidef := hB.smul (by exact_mod_cast sub_nonneg.2 ha1)
  have hsplit : A - B = (A - (a : ℂ) • B) - ((1 - a : ℝ) : ℂ) • B := by
    push_cast; rw [sub_smul, one_smul]; abel
  rw [hsplit]
  refine (traceNorm_sub_le hD.1 hE.1).trans (le_of_eq ?_)
  rw [traceNorm_of_posSemidef hD, traceNorm_of_posSemidef hE, trace_sub, trace_smul, trace_smul,
    tA, tB]
  simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- For every ancilla `k` and every operator `X`:
`‖(E ⊗ id_k − V₀ ⊗ id_k)(X)‖₁ ≤ 2 (1 − (1 − ℓ) p_{i₀}) ‖X‖₁`. -/
theorem traceNorm_noisy_sub_ideal_le_general {U : ι → Matrix n n ℂ}
    (hU : ∀ i, U i ∈ unitaryGroup n ℂ) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (i₀ : ι) (k : Type) [Fintype k] [DecidableEq k]
    (X : Matrix (n × k) (n × k) ℂ) :
    traceNorm (ampliate (noisyChannel U p ℓ) k X - ampliate (idealChannel (U i₀)) k X) ≤
      2 * (1 - (1 - ℓ) * p i₀) * traceNorm X :=
  traceNorm_ampliate_sub_le (noisyChannel_isKraus hU hp hsum hℓ0 hℓ1) (idealChannel_isKraus (hU i₀))
    _ (fun k _ _ _A hA => traceNorm_noisy_sub_ideal_le_psd hU hp hsum hℓ0 hℓ1 i₀ k hA) k X

/-- Upper bound for every ancilla dimension: `‖(E − V₀) ⊗ id_k‖_{1→1} ≤ 2(1 − (1 − ℓ)p_{i₀})`. -/
theorem stabNorm_noisy_ideal_le {U : ι → Matrix n n ℂ} (hU : ∀ i, U i ∈ unitaryGroup n ℂ)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (i₀ : ι) (k : Type) [Fintype k] [DecidableEq k] :
    stabNorm (fun A => noisyChannel U p ℓ A - idealChannel (U i₀) A) k ≤
      2 * (1 - (1 - ℓ) * p i₀) := by
  have hp1 : p i₀ ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ _)
  exact stabNorm_le k (traceNorm_noisy_sub_ideal_le_general hU hp hsum hℓ0 hℓ1 i₀ k)
    (by nlinarith [hp i₀])

/-- **Exact standard diamond norm of the orthogonal-noise error**:
`‖E − V₀‖◇ = 2 (1 − (1 − ℓ) p_{i₀})` for Hilbert–Schmidt-orthogonal unitaries `U_i`
(sup over all operators `X` with `‖X‖₁ ≤ 1` on `ℂ^d ⊗ ℂ^d`). -/
theorem diamondNormDist_noisy_ideal_eq [Nonempty n] {U : ι → Matrix n n ℂ}
    (hU : ∀ i, U i ∈ unitaryGroup n ℂ) (hHS : ∀ i j, i ≠ j → trace ((U i)ᴴ * U j) = 0)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (i₀ : ι) :
    diamondNormDist (noisyChannel U p ℓ) (idealChannel (U i₀)) = 2 * (1 - (1 - ℓ) * p i₀) := by
  have hp1 : p i₀ ≤ 1 := by
    rw [← hsum]; exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ _)
  refine le_antisymm (stabNorm_noisy_ideal_le hU hp hsum hℓ0 hℓ1 i₀ n) ?_
  rw [← traceNorm_noisy_sub_ideal_maxEnt hU hHS hp hsum hℓ0 hℓ1 i₀]
  exact le_stabNorm n (traceNorm_noisy_sub_ideal_le_general hU hp hsum hℓ0 hℓ1 i₀ n)
    (by nlinarith [hp i₀])
    (le_of_eq (traceNorm_density (ketbra_posSemidef _) (by rw [trace_ketbra, omega_norm])))

/-- Agreement with the APEX-QI density-input value. -/
theorem diamondNormDist_eq_diamondDist_noisy [Nonempty n] {U : ι → Matrix n n ℂ}
    (hU : ∀ i, U i ∈ unitaryGroup n ℂ) (hHS : ∀ i j, i ≠ j → trace ((U i)ᴴ * U j) = 0)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (i₀ : ι) :
    diamondNormDist (noisyChannel U p ℓ) (idealChannel (U i₀)) =
      diamondDist (noisyChannel U p ℓ) (idealChannel (U i₀)) := by
  rw [diamondNormDist_noisy_ideal_eq hU hHS hp hsum hℓ0 hℓ1 i₀,
    diamondDist_noisy_ideal_eq hU hHS hp hsum hℓ0 hℓ1 i₀]

end Noise

end APEX.Quantum.Diamond

