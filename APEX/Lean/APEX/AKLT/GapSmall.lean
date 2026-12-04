import APEX.AKLT.GapSmallSOS
import APEX.AKLT.GapRing5

/-!
# Small periodic AKLT rings and the gap for every `N ≥ 3`

* `ring4_gap`, `ring3_gap`: `(1/5)·⟨ψ, Hψ⟩ ≤ ⟨Hψ, Hψ⟩` for the periodic chains of 4 and 3 sites
  (from the exact certificates `sos_GR4`, `sos_GR3`; true gaps `1/3` and `5/6`).
* `ring_gap_all`: for **every** `N ≥ 3`, `(1/10)·⟨ψ, Hψ⟩ ≤ ⟨Hψ, Hψ⟩` (`N ≥ 5` from Knabe,
  `ring_gap`).
* `ring_spectrum_all`: for every `N ≥ 3`, every eigenvalue of `Hring N` is `0` or `≥ 1/10`;
  with `finrank_ring_ker`, the ground state is unique and the gap is `≥ 1/10` uniformly.
* `ring_spectrum_fifth`: for `N ∈ {3, 4}` or `N ≥ 7`, every eigenvalue is `0` or `≥ 1/5`.
-/

namespace APEX.AKLT.Gap

open APEX.AKLT.Chain APEX.AKLT.GroundSpace BigOperators

/-! ## Energy nonnegativity and the eigenvalue consequence (any `N ≥ 2`) -/

lemma ring_energy_nonneg' {N : ℕ} [NeZero N] (hN : 2 ≤ N) (ψ : St N) :
    0 ≤ inner ψ (Hring N ψ) := by
  have o1 : (1 : Fin N) ≠ 0 := by
    simpa using natc_ne_zero (N := N) 1 (by norm_num) (by omega)
  rw [Hring_apply, inner_sum]
  exact Finset.sum_nonneg fun j _ => by
    rw [inner_bond (fun h => o1 (by
      have := congrArg (fun x => x - j) h; simpa using this.symm))]
    exact inner_self_nonneg _

/-- A quadratic-form gap `c·⟨ψ,Hψ⟩ ≤ ‖Hψ‖²` bounds every nonzero eigenvalue by `c`. -/
lemma spectrum_of_gap {N : ℕ} [NeZero N] (hN : 2 ≤ N) (c : ℝ)
    (hgap : ∀ ψ : St N, c * inner ψ (Hring N ψ) ≤ inner (Hring N ψ) (Hring N ψ))
    (ψ : St N) (hψ : ψ ≠ 0) (E : ℝ) (hE : Hring N ψ = E • ψ) : E = 0 ∨ c ≤ E := by
  have hg := hgap ψ
  have hn := ring_energy_nonneg' hN ψ
  have hpos : 0 < inner ψ ψ := by
    rcases (inner_self_nonneg ψ).lt_or_eq with h | h
    · exact h
    · exfalso; apply hψ; funext σ
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => mul_self_nonneg (ψ σ))).1 h.symm σ
        (Finset.mem_univ _)
      simpa using this
  have e1 : inner ψ (E • ψ) = E * inner ψ ψ := by
    simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : inner (E • ψ) (E • ψ) = E * E * inner ψ ψ := by
    simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hE, e1, e2] at hg; rw [hE, e1] at hn
  have hE0 : 0 ≤ E := nonneg_of_mul_nonneg_left (by linarith) hpos
  have h' : E * c ≤ E * E := by nlinarith
  rcases hE0.lt_or_eq with h | h
  · right; exact le_of_mul_le_mul_left h' h
  · left; exact h.symm

/-! ## `N = 4` -/

section Four
variable {L : ℕ} {s0 s1 s2 s3 : Fin L} (hd : Distinct4 s0 s1 s2 s3) (σ : Cfg L) (a b c d : Fin 3)
include hd

lemma upd2_put30 (p q : Fin 3) :
    upd2 (put s0 s1 s2 s3 σ a b c d) s3 s0 (p, q) = put s0 s1 s2 s3 σ q b c p := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hd
  funext j; simp only [upd2, put, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all

lemma hR4_put (ψ : St L) :
    (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ + bond s3 s0 ψ) (put s0 s1 s2 s3 σ a b c d) =
      GR4 (fun a b c d => ψ (put s0 s1 s2 s3 σ a b c d)) a b c d / 6 := by
  simp only [Pi.add_apply, bond, put_s0 hd, put_s1 hd, put_s2 hd, put_s3, Fintype.sum_prod_type,
    upd2_put01 hd, upd2_put12 hd, upd2_put23 hd, upd2_put30 hd, P_eq, GR4]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

omit σ a b c d in
theorem cycle4_gap (ψ : St L) :
    (1 / 5 : ℝ) * inner ψ (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ + bond s3 s0 ψ) ≤
      inner (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ + bond s3 s0 ψ)
        (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ + bond s3 s0 ψ) := by
  set h := bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ + bond s3 s0 ψ with hh
  set F : Cfg L → ℝ := fun σ => h σ * h σ - 1 / 5 * (ψ σ * h σ) with hF
  have key : (81 : ℝ) * ∑ σ, F σ = ∑ σ, ∑ a, ∑ b, ∑ c, ∑ d, F (put s0 s1 s2 s3 σ a b c d) := by
    have e := (swap4 hd).sum_comp (fun x => F x.1)
    simp only [swap4, Equiv.coe_fn_mk, Fintype.sum_prod_type] at e
    rw [e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun σ _ => by push_cast; ring
  have slice : ∀ σ, 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, F (put s0 s1 s2 s3 σ a b c d) := by
    intro σ
    set y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c d => ψ (put s0 s1 s2 s3 σ a b c d)
      with hy
    have hq := sos_GR4 y
    have e : ∑ a, ∑ b, ∑ c, ∑ d, F (put s0 s1 s2 s3 σ a b c d) =
        (5 * (∑ a, ∑ b, ∑ c, ∑ d, GR4 y a b c d ^ 2) -
          6 * (∑ a, ∑ b, ∑ c, ∑ d, y a b c d * GR4 y a b c d)) / 180 := by
      simp only [hF, hh, hR4_put hd, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      simp only [hy]; ring
    rw [e]; linarith
  have hF0 : 0 ≤ ∑ σ, F σ := by
    have := Finset.sum_nonneg fun σ (_ : σ ∈ (Finset.univ : Finset (Cfg L))) => slice σ
    rw [← key] at this; linarith
  have : inner h h - 1 / 5 * inner ψ h = ∑ σ, F σ := by
    simp only [inner, hF, Finset.mul_sum, ← Finset.sum_sub_distrib]
  linarith

end Four

/-- The periodic AKLT chain of 4 sites: `H² ≥ (1/5) H`. -/
theorem ring4_gap (ψ : St 4) :
    (1 / 5 : ℝ) * inner ψ (Hring 4 ψ) ≤ inner (Hring 4 ψ) (Hring 4 ψ) := by
  have hd : Distinct4 (0 : Fin 4) 1 2 3 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have e : Hring 4 ψ = bond 0 1 ψ + bond 1 2 ψ + bond 2 3 ψ + bond 3 0 ψ := by
    rw [Hring_apply, Fin.sum_univ_four]; rfl
  rw [e]; exact cycle4_gap hd ψ

/-! ## `N = 3` -/

section Three
variable {L : ℕ} {s0 s1 s2 : Fin L}

/-- Three pairwise distinct sites. -/
structure Distinct3 (s0 s1 s2 : Fin L) : Prop where
  h01 : s0 ≠ s1
  h02 : s0 ≠ s2
  h12 : s1 ≠ s2

/-- Overwrite three sites. -/
def put3 (s0 s1 s2 : Fin L) (σ : Cfg L) (a b c : Fin 3) : Cfg L :=
  fun j => if j = s2 then c else if j = s1 then b else if j = s0 then a else σ j

variable (hd : Distinct3 s0 s1 s2) (σ : Cfg L) (a b c : Fin 3)
include hd

lemma put3_s0 : put3 s0 s1 s2 σ a b c s0 = a := by simp [put3, hd.h01, hd.h02]
lemma put3_s1 : put3 s0 s1 s2 σ a b c s1 = b := by simp [put3, hd.h12]
omit hd in
lemma put3_s2 : put3 s0 s1 s2 σ a b c s2 = c := by simp [put3]
omit hd in
lemma put3_put3 (a' b' c' : Fin 3) :
    put3 s0 s1 s2 (put3 s0 s1 s2 σ a b c) a' b' c' = put3 s0 s1 s2 σ a' b' c' := by
  funext j; simp only [put3]; split_ifs <;> rfl
omit hd in
lemma put3_self : put3 s0 s1 s2 σ (σ s0) (σ s1) (σ s2) = σ := by
  funext j; simp only [put3]; split_ifs <;> subst_vars <;> rfl

lemma upd2_put3_01 (p q : Fin 3) :
    upd2 (put3 s0 s1 s2 σ a b c) s0 s1 (p, q) = put3 s0 s1 s2 σ p q c := by
  obtain ⟨h01, h02, h12⟩ := hd
  funext j; simp only [upd2, put3, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all
lemma upd2_put3_12 (p q : Fin 3) :
    upd2 (put3 s0 s1 s2 σ a b c) s1 s2 (p, q) = put3 s0 s1 s2 σ a p q := by
  obtain ⟨h01, h02, h12⟩ := hd
  funext j; simp only [upd2, put3, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all
lemma upd2_put3_20 (p q : Fin 3) :
    upd2 (put3 s0 s1 s2 σ a b c) s2 s0 (p, q) = put3 s0 s1 s2 σ q b p := by
  obtain ⟨h01, h02, h12⟩ := hd
  funext j; simp only [upd2, put3, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all

lemma hR3_put (ψ : St L) :
    (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s0 ψ) (put3 s0 s1 s2 σ a b c) =
      GR3 (fun a b c => ψ (put3 s0 s1 s2 σ a b c)) a b c / 6 := by
  simp only [Pi.add_apply, bond, put3_s0 hd, put3_s1 hd, put3_s2, Fintype.sum_prod_type,
    upd2_put3_01 hd, upd2_put3_12 hd, upd2_put3_20 hd, P_eq, GR3]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

omit σ a b c in
def swap3 : Equiv (Cfg L × (Fin 3 × Fin 3 × Fin 3)) (Cfg L × (Fin 3 × Fin 3 × Fin 3)) where
  toFun x := (put3 s0 s1 s2 x.1 x.2.1 x.2.2.1 x.2.2.2, (x.1 s0, x.1 s1, x.1 s2))
  invFun x := (put3 s0 s1 s2 x.1 x.2.1 x.2.2.1 x.2.2.2, (x.1 s0, x.1 s1, x.1 s2))
  left_inv x := by
    obtain ⟨σ, a, b, c⟩ := x
    simp only [put3_s0 hd, put3_s1 hd, put3_s2, put3_put3, put3_self]
  right_inv x := by
    obtain ⟨σ, a, b, c⟩ := x
    simp only [put3_s0 hd, put3_s1 hd, put3_s2, put3_put3, put3_self]

omit σ a b c in
theorem cycle3_gap (ψ : St L) :
    (1 / 5 : ℝ) * inner ψ (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s0 ψ) ≤
      inner (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s0 ψ)
        (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s0 ψ) := by
  set h := bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s0 ψ with hh
  set F : Cfg L → ℝ := fun σ => h σ * h σ - 1 / 5 * (ψ σ * h σ) with hF
  have key : (27 : ℝ) * ∑ σ, F σ = ∑ σ, ∑ a, ∑ b, ∑ c, F (put3 s0 s1 s2 σ a b c) := by
    have e := (swap3 hd).sum_comp (fun x => F x.1)
    simp only [swap3, Equiv.coe_fn_mk, Fintype.sum_prod_type] at e
    rw [e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun σ _ => by push_cast; ring
  have slice : ∀ σ, 0 ≤ ∑ a, ∑ b, ∑ c, F (put3 s0 s1 s2 σ a b c) := by
    intro σ
    set y : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c => ψ (put3 s0 s1 s2 σ a b c) with hy
    have hq := sos_GR3 y
    have e : ∑ a, ∑ b, ∑ c, F (put3 s0 s1 s2 σ a b c) =
        (5 * (∑ a, ∑ b, ∑ c, GR3 y a b c ^ 2) -
          6 * (∑ a, ∑ b, ∑ c, y a b c * GR3 y a b c)) / 180 := by
      simp only [hF, hh, hR3_put hd, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      simp only [hy]; ring
    rw [e]; linarith
  have hF0 : 0 ≤ ∑ σ, F σ := by
    have := Finset.sum_nonneg fun σ (_ : σ ∈ (Finset.univ : Finset (Cfg L))) => slice σ
    rw [← key] at this; linarith
  have : inner h h - 1 / 5 * inner ψ h = ∑ σ, F σ := by
    simp only [inner, hF, Finset.mul_sum, ← Finset.sum_sub_distrib]
  linarith

end Three

/-- The periodic AKLT chain of 3 sites: `H² ≥ (1/5) H`. -/
theorem ring3_gap (ψ : St 3) :
    (1 / 5 : ℝ) * inner ψ (Hring 3 ψ) ≤ inner (Hring 3 ψ) (Hring 3 ψ) := by
  have hd : Distinct3 (0 : Fin 3) 1 2 := ⟨by decide, by decide, by decide⟩
  have e : Hring 3 ψ = bond 0 1 ψ + bond 1 2 ψ + bond 2 0 ψ := by
    rw [Hring_apply, Fin.sum_univ_three]; rfl
  rw [e]; exact cycle3_gap hd ψ

/-! ## All `N ≥ 3` -/

/-- **Uniform gap for every ring length `N ≥ 3`**: `H² ≥ (1/10) H`. -/
theorem ring_gap_all {N : ℕ} [NeZero N] (hN : 3 ≤ N) (ψ : St N) :
    (1 / 10 : ℝ) * inner ψ (Hring N ψ) ≤ inner (Hring N ψ) (Hring N ψ) := by
  rcases Nat.lt_or_ge N 5 with h5 | h5
  · have hn := ring_energy_nonneg' (by omega) ψ
    have : (1 / 5 : ℝ) * inner ψ (Hring N ψ) ≤ inner (Hring N ψ) (Hring N ψ) := by
      rcases (show N = 3 ∨ N = 4 by omega) with rfl | rfl
      · exact ring3_gap ψ
      · exact ring4_gap ψ
    linarith
  · exact ring_gap h5 ψ

/-- **Spectral gap for every `N ≥ 3`**: each eigenvalue of `Hring N` is `0` or `≥ 1/10`
(and by `finrank_ring_ker` the eigenvalue `0` is simple). -/
theorem ring_spectrum_all {N : ℕ} [NeZero N] (hN : 3 ≤ N) (ψ : St N) (hψ : ψ ≠ 0) (E : ℝ)
    (hE : Hring N ψ = E • ψ) : E = 0 ∨ 1 / 10 ≤ E :=
  spectrum_of_gap (by omega) _ (ring_gap_all hN) ψ hψ E hE

/-- Gap `≥ 1/5` for `N = 3, 4` and for every `N ≥ 7`. -/
theorem ring_spectrum_fifth {N : ℕ} [NeZero N] (hN : N = 3 ∨ N = 4 ∨ 7 ≤ N) (ψ : St N)
    (hψ : ψ ≠ 0) (E : ℝ) (hE : Hring N ψ = E • ψ) : E = 0 ∨ 1 / 5 ≤ E := by
  rcases hN with rfl | rfl | h7
  · exact spectrum_of_gap (by norm_num) _ ring3_gap ψ hψ E hE
  · exact spectrum_of_gap (by norm_num) _ ring4_gap ψ hψ E hE
  · exact spectrum_of_gap (by omega) _ (ring_gap5 h7) ψ hψ E hE

end APEX.AKLT.Gap

