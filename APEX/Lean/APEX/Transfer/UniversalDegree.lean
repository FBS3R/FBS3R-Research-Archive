import APEX.Transfer.Universal

/-!
# Universal constraint automata: a numerator degree bound

With `s = |Q|`, `D = det(1 - z T0)` (`deg D ≤ s`) and `k ≥ 1`:

**Theorem (`chain_rational_deg`).**  There is `P ∈ ℤ[z]` with
`deg P ≤ (s + 2)⌊k/2⌋ + s + 1` and `(∑ₙ Tr (chainMat R H n)^k zⁿ) · D^(⌊k/2⌋+1) = P`.

**Theorem (`ring_rational_deg`).**  The same bound for the ring.

The bound is uniform but not sharp (for PXP, `s = 2`, it gives `4m + 3` against the sharp
`3m - 2` of `APEX.PXP.pxp_moment_rational`).  Proof: the induction of `UniversalCore` with
degree bookkeeping; the adjugate of `1 - z T0` has entries of degree `≤ s`.
-/

namespace APEX.Transfer.Universal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset PowerSeries
open scoped Matrix

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]
variable {k : ℕ}

/-- `GoodD S e d` : `S · Dpol^e` is a polynomial of degree `≤ d`. -/
def GoodD (S : PowerSeries ℤ) (e d : ℕ) : Prop :=
  ∃ p : Polynomial ℤ, p.natDegree ≤ d ∧ S * (Dpol R : PowerSeries ℤ) ^ e = (p : PowerSeries ℤ)

lemma natDegree_det_le_card (A : Matrix Q Q (Polynomial ℤ)) (h : ∀ i j, (A i j).natDegree ≤ 1) :
    A.det.natDegree ≤ Fintype.card Q := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ univ, (A (σ i) i).natDegree ≤ ∑ _i ∈ (univ : Finset Q), 1 :=
        sum_le_sum (fun i _ => h _ _)
    _ = Fintype.card Q := by simp

lemma natDegree_Mpol_le (i j : Q) : (Mpol R i j).natDegree ≤ 1 := by
  simp only [Mpol, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have := Polynomial.natDegree_X_le (R := ℤ)
    simp only [Polynomial.natDegree_C]
    omega

lemma natDegree_Dpol_le : (Dpol R).natDegree ≤ Fintype.card Q :=
  natDegree_det_le_card _ (natDegree_Mpol_le R)

lemma natDegree_adj_le (i j : Q) : ((Mpol R).adjugate i j).natDegree ≤ Fintype.card Q := by
  rw [Matrix.adjugate_apply]
  refine natDegree_det_le_card _ (fun a b => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact natDegree_Mpol_le R _ _

variable {R}

lemma GoodD.good {S : PowerSeries ℤ} {e d : ℕ} (h : GoodD R S e d) : Good R S e := by
  obtain ⟨p, -, hp⟩ := h; exact ⟨p, hp⟩

lemma GoodD.zero (e d : ℕ) : GoodD R 0 e d := ⟨0, by simp, by simp⟩

lemma GoodD.add {S S' : PowerSeries ℤ} {e d : ℕ} (h : GoodD R S e d) (h' : GoodD R S' e d) :
    GoodD R (S + S') e d := by
  obtain ⟨p, hp, hS⟩ := h
  obtain ⟨p', hp', hS'⟩ := h'
  exact ⟨p + p', (Polynomial.natDegree_add_le _ _).trans (max_le hp hp'),
    by rw [add_mul, hS, hS', Polynomial.coe_add]⟩

lemma GoodD.sum {ι : Type*} (s : Finset ι) (S : ι → PowerSeries ℤ) {e d : ℕ}
    (h : ∀ i ∈ s, GoodD R (S i) e d) : GoodD R (∑ i ∈ s, S i) e d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GoodD.zero (R := R) e d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma GoodD.mono {S : PowerSeries ℤ} {e d d' : ℕ} (h : GoodD R S e d) (hd : d ≤ d') :
    GoodD R S e d' := by
  obtain ⟨p, hp, hS⟩ := h; exact ⟨p, hp.trans hd, hS⟩

lemma GoodD.lift {S : PowerSeries ℤ} {e d : ℕ} (h : GoodD R S e d) :
    GoodD R S (e + 1) (d + Fintype.card Q) := by
  obtain ⟨p, hp, hS⟩ := h
  exact ⟨p * Dpol R, (Polynomial.natDegree_mul_le).trans (add_le_add hp (natDegree_Dpol_le R)),
    by rw [pow_succ, ← mul_assoc, hS, Polynomial.coe_mul]⟩

lemma GoodD.lift_many {S : PowerSeries ℤ} {e d : ℕ} (h : GoodD R S e d) (j : ℕ) :
    GoodD R S (e + j) (d + Fintype.card Q * j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := ih.lift
    rw [show e + (j + 1) = e + j + 1 by ring, show d + Fintype.card Q * (j + 1) =
      d + Fintype.card Q * j + Fintype.card Q by ring]
    exact this

lemma GoodD.X_mul {S : PowerSeries ℤ} {e d : ℕ} (h : GoodD R S e d) : GoodD R (X * S) e (d + 1) := by
  obtain ⟨p, hp, hS⟩ := h
  refine ⟨Polynomial.X * p, ?_, by rw [mul_assoc, hS, Polynomial.coe_mul, Polynomial.coe_X]⟩
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := Polynomial.natDegree_X_le (R := ℤ)
  omega

lemma GoodD.C (c : ℤ) (e : ℕ) : GoodD R (PowerSeries.C c) e (Fintype.card Q * e) := by
  refine ⟨Polynomial.C c * Dpol R ^ e, ?_,
    by rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C]⟩
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_pow_le).trans ?_
  rw [mul_comm e]
  exact Nat.mul_le_mul_right _ (natDegree_Dpol_le R)

lemma GoodD.ite {S : PowerSeries ℤ} {e d : ℕ} (P : Prop) [Decidable P] (h : P → GoodD R S e d) :
    GoodD R (if P then S else 0) e d := by
  split_ifs with hp
  · exact h hp
  · exact GoodD.zero e d

variable (R)

lemma goodD_of_vecMul {v b : Q → PowerSeries ℤ} {e d : ℕ}
    (hv : ∀ q, (v ᵥ* Mser R) q = X * b q) (hb : ∀ p, GoodD R (b p) e d) (q : Q) :
    GoodD R (v q) (e + 1) (d + 1 + Fintype.card Q) := by
  have key : (v ᵥ* Mser R) ᵥ* (Mser R).adjugate = (Mser R).det • v := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hu : v ᵥ* Mser R = fun p => X * b p := funext hv
  have hq := congrFun key q
  rw [Pi.smul_apply, smul_eq_mul, det_Mser, hu] at hq
  have hadj : (Mser R).adjugate = (φ).mapMatrix (Mpol R).adjugate := by
    rw [Mser, RingHom.map_adjugate]
  rw [hadj] at hq
  choose P hPd hP using hb
  refine ⟨∑ p, Polynomial.X * P p * Matrix.adjugate (Mpol R) p q, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun p _ => ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine add_le_add ((Polynomial.natDegree_mul_le).trans ?_) (natDegree_adj_le R p q)
    have := Polynomial.natDegree_X_le (R := ℤ)
    have := hPd p
    omega
  rw [show v q * (Dpol R : PowerSeries ℤ) ^ (e + 1) =
    (Dpol R : PowerSeries ℤ) ^ e * ((Dpol R : PowerSeries ℤ) * v q) by ring, ← hq]
  simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, mul_sum]
  change _ = φ (∑ p, Polynomial.X * P p * Matrix.adjugate (Mpol R) p q)
  rw [map_sum]
  refine sum_congr rfl (fun p _ => ?_)
  rw [map_mul, map_mul]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [← hP p, Polynomial.coe_X]
  ring

lemma goodD_cst [NeZero k] (w : Traj Q k → ℤ) (F : Finset (Fin k)) {e d : ℕ}
    (hd : Fintype.card Q * e ≤ d)
    (hact : ∀ β : Traj Q k, (flips β).Nonempty → GoodD R (G R H w β F) e d) (q : Q) :
    GoodD R (G R H w (cst q) F) (e + 1) (d + 1 + Fintype.card Q) := by
  set v : Q → PowerSeries ℤ := fun q => G R H w (cst q) F with hvdef
  set b : Q → PowerSeries ℤ := fun q => PowerSeries.C (if F = ∅ then w (cst q) else 0) +
    ∑ β ∈ act Q k, (if Compat R β (cst q) then G R H w β F else 0) with hbdef
  have hv : ∀ q, (v ᵥ* Mser R) q = X * b q := by
    intro q
    rw [vecMul_Mser]
    have h := G_rec R H w (cst q) F
    rw [if_pos ⟨by simp [flips_cst], ok_cst H q⟩, flips_cst, sdiff_empty, sum_split] at h
    simp only [compat_cst] at h
    simp only [hvdef, hbdef, h]
    ring
  have hb : ∀ p, GoodD R (b p) e d := by
    intro p
    refine ((GoodD.C _ _).mono hd).add
      (GoodD.sum _ _ (fun β hβ => GoodD.ite _ (fun _ => hact β ?_)))
    exact (mem_filter.1 hβ).2
  exact goodD_of_vecMul R hv hb q

theorem goodD_act [NeZero k] (w : Traj Q k → ℤ) :
    ∀ (c : ℕ) (F : Finset (Fin k)), F.card = c → ∀ β : Traj Q k, (flips β).Nonempty →
      GoodD R (G R H w β F) (F.card / 2) ((Fintype.card Q + 2) * (F.card / 2)) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro F hc β hβ
  rw [G_rec]
  set s := Fintype.card Q with hs
  by_cases hsub : flips β ⊆ F ∧ Ok H β
  swap
  · rw [if_neg hsub, mul_zero]; exact GoodD.zero _ _
  rw [if_pos hsub]
  set F₀ := F \ flips β with hF₀
  have h2 := two_le_card_flips hβ
  have hcard : F₀.card + (flips β).card = F.card := by
    rw [hF₀, card_sdiff_of_subset hsub.1]
    have := card_le_card hsub.1
    omega
  have hlt : F₀.card < c := by omega
  set e₀ := F₀.card / 2 with he₀
  set e' := F.card / 2 with he'
  have hle : e₀ + 1 ≤ e' := by omega
  have IH : ∀ β₀ : Traj Q k, (flips β₀).Nonempty → GoodD R (G R H w β₀ F₀) e₀ ((s + 2) * e₀) :=
    fun β₀ hβ₀ => ih F₀.card hlt F₀ rfl β₀ hβ₀
  have hall : ∀ β₀ : Traj Q k, GoodD R (G R H w β₀ F₀) (e₀ + 1) ((s + 2) * e₀ + 1 + s) := by
    intro β₀
    by_cases h0 : flips β₀ = ∅
    · rw [eq_cst_of_flips_eq_empty h0]
      exact goodD_cst R H w F₀ (by nlinarith) IH _
    · exact (IH β₀ (nonempty_iff_ne_empty.2 h0)).lift.mono (by omega)
  have hS : GoodD R (PowerSeries.C (if F \ flips β = ∅ then w β else 0) +
      ∑ β₀ : Traj Q k, (if Compat R β₀ β then G R H w β₀ (F \ flips β) else 0)) (e₀ + 1)
      ((s + 2) * e₀ + 1 + s) :=
    ((GoodD.C _ _).mono (by nlinarith)).add
      (GoodD.sum _ _ (fun β₀ _ => GoodD.ite _ (fun _ => hall β₀)))
  have := (hS.lift_many (e' - (e₀ + 1))).X_mul
  rw [show e₀ + 1 + (e' - (e₀ + 1)) = e' by omega] at this
  refine this.mono ?_
  have : s * (e' - (e₀ + 1)) + s * (e₀ + 1) = s * e' := by
    rw [← mul_add]; congr 1; omega
  nlinarith

theorem goodD_all [NeZero k] (w : Traj Q k → ℤ) (β : Traj Q k) :
    GoodD R (G R H w β univ) (k / 2 + 1) ((Fintype.card Q + 2) * (k / 2) + Fintype.card Q + 1) := by
  have hact : ∀ β : Traj Q k, (flips β).Nonempty →
      GoodD R (G R H w β univ) (k / 2) ((Fintype.card Q + 2) * (k / 2)) := by
    intro β hβ
    have := goodD_act R H w _ univ rfl β hβ
    simpa using this
  by_cases h0 : flips β = ∅
  · rw [eq_cst_of_flips_eq_empty h0]
    exact (goodD_cst R H w univ (Nat.mul_le_mul_right _ (by omega)) hact _).mono (by omega)
  · exact (hact β (nonempty_iff_ne_empty.2 h0)).lift.mono (by omega)

/-- **Degree bound, open chain.** -/
theorem chain_rational_deg (hk : 1 ≤ k) :
    ∃ P : Polynomial ℤ, P.natDegree ≤ (Fintype.card Q + 2) * (k / 2) + Fintype.card Q + 1 ∧
      PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) *
        (((T0 R).charpolyRev : Polynomial ℤ) : PowerSeries ℤ) ^ (k / 2 + 1) =
          (P : PowerSeries ℤ) := by
  have : NeZero k := ⟨by omega⟩
  rw [chain_series]
  exact GoodD.sum _ _ (fun β _ => goodD_all R H _ β)

/-- **Degree bound, ring.** -/
theorem ring_rational_deg (hk : 1 ≤ k) :
    ∃ P : Polynomial ℤ, P.natDegree ≤ (Fintype.card Q + 2) * (k / 2) + Fintype.card Q + 1 ∧
      PowerSeries.mk (fun n => Matrix.trace (ringMat R H n ^ k)) *
        (((T0 R).charpolyRev : Polynomial ℤ) : PowerSeries ℤ) ^ (k / 2 + 1) =
          (P : PowerSeries ℤ) := by
  have : NeZero k := ⟨by omega⟩
  rw [ring_series]
  exact GoodD.sum _ _ (fun s _ => GoodD.sum _ _ (fun β _ =>
    GoodD.ite _ (fun _ => goodD_all R H _ β)))

end APEX.Transfer.Universal

