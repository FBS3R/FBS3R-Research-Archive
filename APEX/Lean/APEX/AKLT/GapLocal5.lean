import APEX.AKLT.GapSOS5b
import APEX.AKLT.GapSOS5c
import APEX.AKLT.GapSOS5d

/-!
# AKLT spin-1 chain: certified local gap of the 5-site open block

`h₅ = P₂(0,1) + P₂(1,2) + P₂(2,3) + P₂(3,4)` on five spin-1 sites (243-dimensional),
numerically `Δ₅ ≈ 0.41324`. We prove `h₅² ≥ (2/5)·h₅`:
* `quad5_nonneg`: `12⟨y, G5 y⟩ ≤ 5‖G5 y‖²` (`G5 = 6h₅`), assembled from the eleven total-`S^z`
  sector certificates `sec5_0 … sec5_10` (exact rational `LDLᵀ` sums of squares, 239 squares in
  all, in `GapSOS5a/b/c/d`);
* `local_gap5`: for five pairwise distinct sites of a chain of any length,
  `(2/5)⟨ψ, hψ⟩ ≤ ⟨hψ, hψ⟩` with `h = P₂(s₀,s₁) + P₂(s₁,s₂) + P₂(s₂,s₃) + P₂(s₃,s₄)`.
-/

namespace APEX.AKLT.Gap

open APEX.AKLT.Chain APEX.AKLT.GroundSpace BigOperators

set_option maxHeartbeats 0 in
/-- `h₅² ≥ (2/5) h₅` on five sites, polynomial form. -/
theorem quad5_nonneg (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    12 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, y a b c d e * G5 y a b c d e) ≤
      5 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, G5 y a b c d e ^ 2) := by
  have := sec5_0 y; have := sec5_1 y; have := sec5_2 y; have := sec5_3 y; have := sec5_4 y
  have := sec5_5 y; have := sec5_6 y; have := sec5_7 y; have := sec5_8 y; have := sec5_9 y
  have := sec5_10 y
  simp only [Fin.sum_univ_three]
  linarith

section Slice5

variable {L : ℕ} {s0 s1 s2 s3 s4 : Fin L}

/-- Five pairwise distinct sites. -/
structure Distinct5 (s0 s1 s2 s3 s4 : Fin L) : Prop where
  h01 : s0 ≠ s1
  h02 : s0 ≠ s2
  h03 : s0 ≠ s3
  h04 : s0 ≠ s4
  h12 : s1 ≠ s2
  h13 : s1 ≠ s3
  h14 : s1 ≠ s4
  h23 : s2 ≠ s3
  h24 : s2 ≠ s4
  h34 : s3 ≠ s4

/-- Overwrite the five sites `s0, …, s4` of `σ` by `a, …, e`. -/
def put5 (s0 s1 s2 s3 s4 : Fin L) (σ : Cfg L) (a b c d e : Fin 3) : Cfg L :=
  fun j => if j = s4 then e else if j = s3 then d else if j = s2 then c else if j = s1 then b
    else if j = s0 then a else σ j

variable (hd : Distinct5 s0 s1 s2 s3 s4) (σ : Cfg L) (a b c d e : Fin 3)
include hd

lemma put5_s0 : put5 s0 s1 s2 s3 s4 σ a b c d e s0 = a := by
  simp [put5, hd.h01, hd.h02, hd.h03, hd.h04]
lemma put5_s1 : put5 s0 s1 s2 s3 s4 σ a b c d e s1 = b := by
  simp [put5, hd.h12, hd.h13, hd.h14]
lemma put5_s2 : put5 s0 s1 s2 s3 s4 σ a b c d e s2 = c := by
  simp [put5, hd.h23, hd.h24]
lemma put5_s3 : put5 s0 s1 s2 s3 s4 σ a b c d e s3 = d := by
  simp [put5, hd.h34]
omit hd in
lemma put5_s4 : put5 s0 s1 s2 s3 s4 σ a b c d e s4 = e := by
  simp [put5]
omit hd in
lemma put5_put5 (a' b' c' d' e' : Fin 3) :
    put5 s0 s1 s2 s3 s4 (put5 s0 s1 s2 s3 s4 σ a b c d e) a' b' c' d' e' =
      put5 s0 s1 s2 s3 s4 σ a' b' c' d' e' := by
  funext j; simp only [put5]; split_ifs <;> rfl
omit hd in
lemma put5_self : put5 s0 s1 s2 s3 s4 σ (σ s0) (σ s1) (σ s2) (σ s3) (σ s4) = σ := by
  funext j; simp only [put5]; split_ifs <;> subst_vars <;> rfl

lemma upd2_put5_01 (p q : Fin 3) :
    upd2 (put5 s0 s1 s2 s3 s4 σ a b c d e) s0 s1 (p, q) = put5 s0 s1 s2 s3 s4 σ p q c d e := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := hd
  funext j; simp only [upd2, put5, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all
lemma upd2_put5_12 (p q : Fin 3) :
    upd2 (put5 s0 s1 s2 s3 s4 σ a b c d e) s1 s2 (p, q) = put5 s0 s1 s2 s3 s4 σ a p q d e := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := hd
  funext j; simp only [upd2, put5, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all
lemma upd2_put5_23 (p q : Fin 3) :
    upd2 (put5 s0 s1 s2 s3 s4 σ a b c d e) s2 s3 (p, q) = put5 s0 s1 s2 s3 s4 σ a b p q e := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := hd
  funext j; simp only [upd2, put5, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all
lemma upd2_put5_34 (p q : Fin 3) :
    upd2 (put5 s0 s1 s2 s3 s4 σ a b c d e) s3 s4 (p, q) = put5 s0 s1 s2 s3 s4 σ a b c p q := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := hd
  funext j; simp only [upd2, put5, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all

/-- `6 h₅` on a configuration with the five sites overwritten is `G5` of the slice. -/
lemma h5_put (ψ : St L) :
    (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ + bond s3 s4 ψ)
        (put5 s0 s1 s2 s3 s4 σ a b c d e) =
      G5 (fun a b c d e => ψ (put5 s0 s1 s2 s3 s4 σ a b c d e)) a b c d e / 6 := by
  simp only [Pi.add_apply, bond, put5_s0 hd, put5_s1 hd, put5_s2 hd, put5_s3 hd, put5_s4,
    Fintype.sum_prod_type, upd2_put5_01 hd, upd2_put5_12 hd, upd2_put5_23 hd, upd2_put5_34 hd,
    P_eq, G5]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

omit σ a b c d e in
/-- The involution `(σ, w) ↦ (σ[s ↦ w], σ|_s)` for five sites. -/
def swap5 : Equiv (Cfg L × (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3))
    (Cfg L × (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3)) where
  toFun x := (put5 s0 s1 s2 s3 s4 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2,
    (x.1 s0, x.1 s1, x.1 s2, x.1 s3, x.1 s4))
  invFun x := (put5 s0 s1 s2 s3 s4 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2,
    (x.1 s0, x.1 s1, x.1 s2, x.1 s3, x.1 s4))
  left_inv x := by
    obtain ⟨σ, a, b, c, d, e⟩ := x
    simp only [put5_s0 hd, put5_s1 hd, put5_s2 hd, put5_s3 hd, put5_s4, put5_put5, put5_self]
  right_inv x := by
    obtain ⟨σ, a, b, c, d, e⟩ := x
    simp only [put5_s0 hd, put5_s1 hd, put5_s2 hd, put5_s3 hd, put5_s4, put5_put5, put5_self]

omit σ a b c d e in
/-- **Local gap of a block of four consecutive bonds** (five distinct sites, chain of any
length): `(2/5)·⟨ψ, hψ⟩ ≤ ⟨hψ, hψ⟩`. -/
theorem local_gap5 (ψ : St L) :
    (2 / 5 : ℝ) * inner ψ (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ + bond s3 s4 ψ) ≤
      inner (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ + bond s3 s4 ψ)
        (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ + bond s3 s4 ψ) := by
  set h := bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ + bond s3 s4 ψ with hh
  set F : Cfg L → ℝ := fun σ => h σ * h σ - 2 / 5 * (ψ σ * h σ) with hF
  have key : (243 : ℝ) * ∑ σ, F σ =
      ∑ σ, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F (put5 s0 s1 s2 s3 s4 σ a b c d e) := by
    have e := (swap5 hd).sum_comp (fun x => F x.1)
    simp only [swap5, Equiv.coe_fn_mk, Fintype.sum_prod_type] at e
    rw [e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun σ _ => by push_cast; ring
  have slice : ∀ σ, 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F (put5 s0 s1 s2 s3 s4 σ a b c d e) := by
    intro σ
    set y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun a b c d e => ψ (put5 s0 s1 s2 s3 s4 σ a b c d e) with hy
    have hq := quad5_nonneg y
    have e : ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F (put5 s0 s1 s2 s3 s4 σ a b c d e) =
        (5 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, G5 y a b c d e ^ 2) -
          12 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, y a b c d e * G5 y a b c d e)) / 180 := by
      simp only [hF, hh, h5_put hd, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun e _ => ?_
      simp only [hy]; ring
    rw [e]; linarith
  have hF0 : 0 ≤ ∑ σ, F σ := by
    have := Finset.sum_nonneg fun σ (_ : σ ∈ (Finset.univ : Finset (Cfg L))) => slice σ
    rw [← key] at this; linarith
  have : inner h h - 2 / 5 * inner ψ h = ∑ σ, F σ := by
    simp only [inner, hF, Finset.mul_sum, ← Finset.sum_sub_distrib]
  linarith

end Slice5

end APEX.AKLT.Gap

