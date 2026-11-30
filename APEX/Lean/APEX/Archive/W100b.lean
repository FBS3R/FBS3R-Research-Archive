import APEX.Archive.W100
import APEX.Quantum.Diamond

open Matrix

set_option linter.unusedSectionVars false

/-!
# FBS3R-W100#3 (Thm 7.1, telescoping diamond bound), general version

Paper (W100, Thm 7.1): for CPTP maps `E_j, U_j` with compatible input/output spaces,
`‖E_n ∘ ⋯ ∘ E_1 − U_n ∘ ⋯ ∘ U_1‖◇ ≤ Σ_j ‖E_j − U_j‖◇`.

`APEX.Archive.W100` proved this for the density-input `diamondDist` on one common space.
This file proves it for the **standard** (all-operator-input) diamond norm of
`APEX.Quantum.Diamond`, for maps between **different** spaces.

## Proved
* `anti_add`, `traceNorm_add_le'`: the triangle inequality `‖A + B‖₁ ≤ ‖A‖₁ + ‖B‖₁` for arbitrary
  (non-Hermitian) operators on `m × k` (through the Hermitian dilation `anti`).
* `traceNorm_ampliate_le`: `‖(Θ ⊗ id_k)(Y)‖₁ ≤ ‖Y‖₁` for every Kraus channel `Θ` and every
  operator `Y` (not only Hermitian ones).
* `stabNorm_comp_le`: for `E₁, U₁ : M_a → M_b`, `E₂, U₂ : M_b → M_c` and **every** ancilla `k`,
  `‖(E₂E₁ − U₂U₁) ⊗ id_k‖₁→₁ ≤ ‖(E₁ − U₁) ⊗ id_k‖₁→₁ + ‖(E₂ − U₂) ⊗ id_k‖₁→₁`.
* `stabNorm_telescope`: the `m`-fold version for a chain of channels
  `E j, U j : M_{σ j} → M_{σ (j+1)}` with arbitrary spaces `σ : ℕ → Type`, any ancilla `k`.
* `cbDist Φ Ψ = sup_k ‖(Φ − Ψ) ⊗ id_k‖₁→₁` over **all** finite ancillas (the completely bounded
  trace norm, the textbook definition of the diamond norm); `diamondNormDist_le_cbDist`,
  `cbDist_le_two`.
* **`cbDist_telescope`**: Thm 7.1 for chains between arbitrary spaces in the `cbDist` norm.
* **`diamondNormDist_telescope`**: Thm 7.1 for the standard `diamondNormDist` (ancilla of the
  input dimension) when all maps act on one common space.
* `traceNorm_pad`, `ampliate_pad`, `stabNorm_le_relab`, **`stabNorm_mono`**: the stabilised norm
  is monotone in the ancilla dimension (`|k| ≤ |k'|`).
* **`diamondNormDist_telescope_mono`**: Thm 7.1 for the standard `diamondNormDist` for chains
  between different spaces whenever the first input space is the smallest (`|σ 0| ≤ |σ j|`).

## Not done
`cbDist = diamondNormDist` for maps between different spaces needs the hard direction of
Watrous, TQI Thm 3.46 (an ancilla of the input dimension already attains the supremum, i.e.
`stabNorm Δ k ≤ stabNorm Δ n` for `|k| > |n|`, via Schmidt decomposition); only the easy direction
(monotonicity) is formalised. Hence, for chains through a space smaller than the first input
space, the result is stated for `cbDist`.
-/

namespace APEX.Archive.W100b

open APEX.Quantum APEX.Quantum.Diamond

section Tools
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {k : Type} [Fintype k] [DecidableEq k]

theorem anti_add (M N : Matrix (m × k) (m × k) ℂ) : anti (M + N) = anti M + anti N := by
  ext ⟨x, α⟩ ⟨x', β⟩
  rcases α with a | a <;> rcases β with b | b <;> simp

/-- Triangle inequality for the trace norm of arbitrary operators on `m × k`. -/
theorem traceNorm_add_le' (A B : Matrix (m × k) (m × k) ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  have h := traceNorm_add_le (anti_isHermitian A) (anti_isHermitian B)
  rw [← anti_add, traceNorm_anti, traceNorm_anti, traceNorm_anti] at h
  linarith

/-- Trace-norm contractivity of `Θ ⊗ id_k` on arbitrary operators. -/
theorem traceNorm_ampliate_le {Θ : Matrix n n ℂ → Matrix m m ℂ} (hΘ : IsKrausChannel Θ)
    (Y : Matrix (n × k) (n × k) ℂ) : traceNorm (ampliate Θ k Y) ≤ traceNorm Y := by
  have h := (hΘ.tensorId (k := k ⊕ k)).traceNorm_le (anti_isHermitian Y)
  rw [ampliate_anti hΘ, traceNorm_anti, traceNorm_anti] at h
  linarith

theorem stab_bound {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) (X : Matrix (n × k) (n × k) ℂ) :
    traceNorm (ampliate Φ k X - ampliate Ψ k X) ≤ 2 * traceNorm X :=
  traceNorm_ampliate_sub_le hΦ hΨ 2
    (fun k _ _ A hA => traceNorm_ampliate_sub_le_two_trace hΦ hΨ k A hA) k X

theorem le_stabNorm' {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) {X : Matrix (n × k) (n × k) ℂ} (hX : traceNorm X ≤ 1) :
    traceNorm (ampliate Φ k X - ampliate Ψ k X) ≤ stabNorm (fun A => Φ A - Ψ A) k :=
  le_stabNorm k (stab_bound hΦ hΨ) (by norm_num) hX

theorem stabNorm_nonneg {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) : 0 ≤ stabNorm (fun A => Φ A - Ψ A) k :=
  (traceNorm_nonneg _).trans (le_stabNorm' (X := 0) hΦ hΨ
    (by rw [(traceNorm_eq_zero_iff _).2 rfl]; norm_num))

end Tools

section Comp
variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] {k : Type} [Fintype k] [DecidableEq k]

/-- **Two-step telescoping, any ancilla, different spaces.** -/
theorem stabNorm_comp_le {E₁ U₁ : Matrix a a ℂ → Matrix b b ℂ} {E₂ U₂ : Matrix b b ℂ → Matrix c c ℂ}
    (hE₁ : IsKrausChannel E₁) (hU₁ : IsKrausChannel U₁) (hE₂ : IsKrausChannel E₂)
    (hU₂ : IsKrausChannel U₂) :
    stabNorm (fun A => (E₂ ∘ E₁) A - (U₂ ∘ U₁) A) k ≤
      stabNorm (fun A => E₁ A - U₁ A) k + stabNorm (fun A => E₂ A - U₂ A) k := by
  refine csSup_le ⟨_, 0, by simp [(traceNorm_eq_zero_iff (0 : Matrix (a × k) (a × k) ℂ)).2 rfl],
    rfl⟩ ?_
  rintro r ⟨X, hX, rfl⟩
  rw [ampliate_sub, ampliate_comp, ampliate_comp]
  have e : ampliate E₂ k (ampliate E₁ k X) - ampliate U₂ k (ampliate U₁ k X) =
      ampliate E₂ k (ampliate E₁ k X - ampliate U₁ k X) +
        (ampliate E₂ k (ampliate U₁ k X) - ampliate U₂ k (ampliate U₁ k X)) := by
    rw [← (hE₂.tensorId (k := k)).map_sub]; abel
  rw [e]
  refine (traceNorm_add_le' _ _).trans (add_le_add ?_ ?_)
  · exact (traceNorm_ampliate_le hE₂ _).trans (le_stabNorm' hE₁ hU₁ hX)
  · exact le_stabNorm' hE₂ hU₂ ((traceNorm_ampliate_le hU₁ X).trans hX)

end Comp

section Chain
variable (σ : ℕ → Type) [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]

/-- A chain of maps `M_{σ j} → M_{σ (j+1)}`. -/
abbrev Chain := (j : ℕ) → Matrix (σ j) (σ j) ℂ → Matrix (σ (j + 1)) (σ (j + 1)) ℂ

variable {σ}

/-- `compH E m = E (m-1) ∘ ⋯ ∘ E 0 : M_{σ 0} → M_{σ m}`. -/
def compH (E : Chain σ) : (m : ℕ) → Matrix (σ 0) (σ 0) ℂ → Matrix (σ m) (σ m) ℂ
  | 0 => fun ρ => ρ
  | m + 1 => E m ∘ compH E m

theorem compH_isKraus {E : Chain σ} (hE : ∀ j, IsKrausChannel (E j)) :
    ∀ m, IsKrausChannel (compH E m)
  | 0 => isKrausChannel_id
  | m + 1 => (compH_isKraus hE m).comp (hE m)

/-- **Telescoping for every ancilla**, chains between arbitrary spaces. -/
theorem stabNorm_telescope {E U : Chain σ} (hE : ∀ j, IsKrausChannel (E j))
    (hU : ∀ j, IsKrausChannel (U j)) (k : Type) [Fintype k] [DecidableEq k] (m : ℕ) :
    stabNorm (fun A => compH E m A - compH U m A) k ≤
      ∑ j ∈ Finset.range m, stabNorm (fun A => E j A - U j A) k := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine stabNorm_le k (fun X => ?_) le_rfl
    simp only [compH, sub_self, (traceNorm_eq_zero_iff _).2 rfl, zero_mul, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (stabNorm_comp_le (compH_isKraus hE m) (compH_isKraus hU m) (hE m) (hU m)).trans
      (by linarith)

end Chain

section CB
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The completely bounded trace-norm distance (diamond norm with an arbitrary finite ancilla):
`cbDist Φ Ψ = sup_k ‖(Φ − Ψ) ⊗ id_k‖_{1→1}`. -/
noncomputable def cbDist (Φ Ψ : Matrix n n ℂ → Matrix m m ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k),
    r = stabNorm (fun A => Φ A - Ψ A) k}

theorem le_cbDist {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) (k : Type) [Fintype k] [DecidableEq k] :
    stabNorm (fun A => Φ A - Ψ A) k ≤ cbDist Φ Ψ := by
  refine le_csSup ⟨2, ?_⟩ ⟨k, inferInstance, inferInstance, rfl⟩
  rintro r ⟨k', _, _, rfl⟩
  exact stabNorm_le_two hΦ hΨ k'

theorem cbDist_le {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} {C : ℝ}
    (h : ∀ (k : Type) [Fintype k] [DecidableEq k], stabNorm (fun A => Φ A - Ψ A) k ≤ C) :
    cbDist Φ Ψ ≤ C := by
  refine csSup_le ⟨_, Unit, inferInstance, inferInstance, rfl⟩ ?_
  rintro r ⟨k, _, _, rfl⟩
  exact h k

theorem cbDist_le_two {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) : cbDist Φ Ψ ≤ 2 :=
  cbDist_le fun k _ _ => stabNorm_le_two hΦ hΨ k

/-- The standard diamond distance (ancilla of the input dimension) is at most `cbDist`. -/
theorem diamondNormDist_le_cbDist {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) : diamondNormDist Φ Ψ ≤ cbDist Φ Ψ :=
  le_cbDist hΦ hΨ n

end CB

section Ancilla
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {k j k' : Type} [Fintype k] [DecidableEq k] [Fintype j] [DecidableEq j] [Fintype k']
  [DecidableEq k']

/-- Zero-padding of the ancilla `k ↪ k ⊕ j`. -/
def pad (X : Matrix (n × k) (n × k) ℂ) : Matrix (n × (k ⊕ j)) (n × (k ⊕ j)) ℂ :=
  reindex (Equiv.prodSumDistrib n k j).symm (Equiv.prodSumDistrib n k j).symm
    (Matrix.fromBlocks X 0 0 0)

@[simp] lemma pad_inl_inl (X : Matrix (n × k) (n × k) ℂ) (x y : n) (a b : k) :
    pad (j := j) X (x, Sum.inl a) (y, Sum.inl b) = X (x, a) (y, b) := rfl
@[simp] lemma pad_inl_inr (X : Matrix (n × k) (n × k) ℂ) (x y : n) (a : k) (b : j) :
    pad (j := j) X (x, Sum.inl a) (y, Sum.inr b) = 0 := rfl
@[simp] lemma pad_inr_inl (X : Matrix (n × k) (n × k) ℂ) (x y : n) (a : j) (b : k) :
    pad (j := j) X (x, Sum.inr a) (y, Sum.inl b) = 0 := rfl
@[simp] lemma pad_inr_inr (X : Matrix (n × k) (n × k) ℂ) (x y : n) (a b : j) :
    pad (j := j) X (x, Sum.inr a) (y, Sum.inr b) = 0 := rfl

lemma traceNorm_pad (X : Matrix (n × k) (n × k) ℂ) : traceNorm (pad (j := j) X) = traceNorm X := by
  rw [pad, traceNorm_reindex, traceNorm_fromBlocks_diag, (traceNorm_eq_zero_iff _).2 rfl, add_zero]

lemma ampliate_pad {Φ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (X : Matrix (n × k) (n × k) ℂ) :
    ampliate Φ (k ⊕ j) (pad X) = pad (ampliate Φ k X) := by
  ext ⟨y, α⟩ ⟨y', β⟩
  have hz : (Matrix.of fun _ _ : n => (0 : ℂ)) = 0 := rfl
  rcases α with a | a <;> rcases β with b | b
  · simp only [ampliate, Matrix.of_apply, pad_inl_inl]
  · simp only [ampliate, Matrix.of_apply, pad_inl_inr]
    rw [hz, IsKrausChannel.map_zero' hΦ]; rfl
  · simp only [ampliate, Matrix.of_apply, pad_inr_inl]
    rw [hz, IsKrausChannel.map_zero' hΦ]; rfl
  · simp only [ampliate, Matrix.of_apply, pad_inr_inr]
    rw [hz, IsKrausChannel.map_zero' hΦ]; rfl

/-- Relabelling of the ancilla. -/
def relab (e : k ≃ k') (X : Matrix (n × k) (n × k) ℂ) : Matrix (n × k') (n × k') ℂ :=
  reindex ((Equiv.refl n).prodCongr e) ((Equiv.refl n).prodCongr e) X

lemma ampliate_relab (Φ : Matrix n n ℂ → Matrix m m ℂ) (e : k ≃ k')
    (X : Matrix (n × k) (n × k) ℂ) : ampliate Φ k' (relab e X) = relab e (ampliate Φ k X) := by
  ext ⟨y, a⟩ ⟨y', b⟩
  simp [ampliate, relab]

/-- Ancilla padding cannot decrease the stabilised norm. -/
theorem stabNorm_le_sum {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) :
    stabNorm (fun A => Φ A - Ψ A) k ≤ stabNorm (fun A => Φ A - Ψ A) (k ⊕ j) := by
  refine csSup_le ⟨_, 0, by simp [(traceNorm_eq_zero_iff (0 : Matrix (n × k) (n × k) ℂ)).2 rfl],
    rfl⟩ ?_
  rintro r ⟨X, hX, rfl⟩
  have h := le_stabNorm' (k := k ⊕ j) hΦ hΨ (X := pad X) (by rw [traceNorm_pad]; exact hX)
  rw [ampliate_pad hΦ, ampliate_pad hΨ, ampliate_sub] at *
  have e : pad (j := j) (ampliate Φ k X) - pad (ampliate Ψ k X) =
      pad (ampliate Φ k X - ampliate Ψ k X) := by
    ext ⟨y, α⟩ ⟨y', β⟩; rcases α with a | a <;> rcases β with b | b <;> simp
  rw [e, traceNorm_pad] at h
  exact h

/-- Relabelling the ancilla does not change the stabilised norm (one direction). -/
theorem stabNorm_le_relab {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) (e : k ≃ k') :
    stabNorm (fun A => Φ A - Ψ A) k ≤ stabNorm (fun A => Φ A - Ψ A) k' := by
  refine csSup_le ⟨_, 0, by simp [(traceNorm_eq_zero_iff (0 : Matrix (n × k) (n × k) ℂ)).2 rfl],
    rfl⟩ ?_
  rintro r ⟨X, hX, rfl⟩
  have h := le_stabNorm' (k := k') hΦ hΨ (X := relab e X)
    (by rw [relab, traceNorm_reindex]; exact hX)
  rw [ampliate_relab, ampliate_relab, ampliate_sub] at *
  rw [show relab e (ampliate Φ k X) - relab e (ampliate Ψ k X) =
      relab e (ampliate Φ k X - ampliate Ψ k X) by ext; simp [relab], relab, traceNorm_reindex] at h
  exact h

/-- **Monotonicity in the ancilla dimension**: `card k ≤ card k'` implies
`‖(Φ − Ψ) ⊗ id_k‖ ≤ ‖(Φ − Ψ) ⊗ id_{k'}‖`. -/
theorem stabNorm_mono {Φ Ψ : Matrix n n ℂ → Matrix m m ℂ} (hΦ : IsKrausChannel Φ)
    (hΨ : IsKrausChannel Ψ) (h : Fintype.card k ≤ Fintype.card k') :
    stabNorm (fun A => Φ A - Ψ A) k ≤ stabNorm (fun A => Φ A - Ψ A) k' := by
  have e : k ⊕ Fin (Fintype.card k' - Fintype.card k) ≃ k' :=
    ((Fintype.equivFin k).sumCongr (Equiv.refl _)).trans
      (finSumFinEquiv.trans ((finCongr (by omega)).trans (Fintype.equivFin k').symm))
  exact (stabNorm_le_sum hΦ hΨ).trans (stabNorm_le_relab hΦ hΨ e)

end Ancilla

/-- **Thm 7.1 for the standard diamond norm, chains between different spaces**, provided the
first input space is the smallest one: if `|σ 0| ≤ |σ j|` for all `j < m`, then
`‖E_{m−1}⋯E_0 − U_{m−1}⋯U_0‖◇ ≤ Σ_{j<m} ‖E_j − U_j‖◇` (`diamondNormDist`, ancilla of the
respective input dimension). -/
theorem diamondNormDist_telescope_mono {σ : ℕ → Type} [∀ j, Fintype (σ j)]
    [∀ j, DecidableEq (σ j)] {E U : Chain σ} (hE : ∀ j, IsKrausChannel (E j))
    (hU : ∀ j, IsKrausChannel (U j)) (m : ℕ)
    (hdim : ∀ j < m, Fintype.card (σ 0) ≤ Fintype.card (σ j)) :
    diamondNormDist (compH E m) (compH U m) ≤ ∑ j ∈ Finset.range m, diamondNormDist (E j) (U j) :=
  (stabNorm_telescope hE hU (σ 0) m).trans (Finset.sum_le_sum fun j hj =>
    stabNorm_mono (hE j) (hU j) (hdim j (Finset.mem_range.1 hj)))

/-- **FBS3R-W100 Thm 7.1 (telescoping), chains between arbitrary spaces**, in the completely
bounded (all-ancilla) diamond norm:
`‖E_{m−1}⋯E_0 − U_{m−1}⋯U_0‖◇ ≤ Σ_{j<m} ‖E_j − U_j‖◇`. -/
theorem cbDist_telescope {σ : ℕ → Type} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]
    {E U : Chain σ} (hE : ∀ j, IsKrausChannel (E j)) (hU : ∀ j, IsKrausChannel (U j)) (m : ℕ) :
    cbDist (compH E m) (compH U m) ≤ ∑ j ∈ Finset.range m, cbDist (E j) (U j) :=
  cbDist_le fun k _ _ => (stabNorm_telescope hE hU k m).trans
    (Finset.sum_le_sum fun j _ => le_cbDist (hE j) (hU j) k)

/-- **FBS3R-W100 Thm 7.1 for the standard diamond norm** (`diamondNormDist`), all channels on
one common space. -/
theorem diamondNormDist_telescope {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {E U : ℕ → Matrix n n ℂ → Matrix n n ℂ} (hE : ∀ j, IsKrausChannel (E j))
    (hU : ∀ j, IsKrausChannel (U j)) (m : ℕ) :
    diamondNormDist (APEX.Archive.W100.compN E m) (APEX.Archive.W100.compN U m) ≤
      ∑ j ∈ Finset.range m, diamondNormDist (E j) (U j) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    refine stabNorm_le n (fun X => ?_) le_rfl
    simp only [APEX.Archive.W100.compN, sub_self, (traceNorm_eq_zero_iff _).2 rfl, zero_mul,
      le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (stabNorm_comp_le (APEX.Archive.W100.compN_isKraus hE m)
      (APEX.Archive.W100.compN_isKraus hU m) (hE m) (hU m)).trans (by
        unfold diamondNormDist at ih ⊢; linarith)

end APEX.Archive.W100b

