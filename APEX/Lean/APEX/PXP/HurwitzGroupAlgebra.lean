import APEX.PXP.HurwitzModes
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Lemmas

import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Nilpotent.Basic
namespace APEX.PXP.HurwitzGroupAlgebra

open APEX.PXP.HurwitzModes AddMonoidAlgebra
open scoped BigOperators

noncomputable def evaluate {R : Type*} [CommSemiring R] (n : ℕ) :
    AddMonoidAlgebra R R →+ R :=
  (Finsupp.liftAddHom (fun b => AddMonoidHom.mulRight (b ^ n))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

@[simp] theorem evaluate_single {R : Type*} [CommSemiring R] (n : ℕ) (b c : R) :
    evaluate n (single b c) = c * b ^ n := by
  simp [evaluate]

noncomputable def series {R : Type*} [CommSemiring R] (f : AddMonoidAlgebra R R) (n : ℕ) : R :=
  evaluate n f

@[simp] theorem series_single {R : Type*} [CommSemiring R] (b c : R) (n : ℕ) :
    series (single b c) n = c * b ^ n := evaluate_single n b c

theorem series_mul {R : Type*} [CommSemiring R] (a b : AddMonoidAlgebra R R) (n : ℕ) :
    series (a*b) n = convolution (series a) (series b) n := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp [series, convolution]
  | add a₁ a₂ h₁ h₂ =>
    rw [add_mul]
    simp only [series, map_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
    simp [series, convolution, mul_add, add_mul, Finset.sum_add_distrib]
  | single x u =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp [series, convolution]
    | add b₁ b₂ h₁ h₂ =>
      rw [mul_add]
      simp only [series, map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
      simp [series, convolution, mul_add, Finset.sum_add_distrib]
    | single y v =>
      rw [single_mul_single, series_single]
      simp only [convolution, series_single]
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ac_rfl

theorem series_expand {R : Type*} [CommSemiring R] [Fintype R]
    (a : AddMonoidAlgebra R R) (n : ℕ) :
    series a n = expand (fun b => a.coeff b) id n := by
  classical
  unfold series evaluate
  change a.coeff.sum (fun b c => c * b ^ n) = _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rfl

theorem quotient_period_of_algebra_unit {R : Type*} [CommRing R] [Fintype R]
    (q : ℕ → R) (f d e : AddMonoidAlgebra R R) (hde : e * d = 1)
    (hd : series d 0 = 1)
    (hq : ∀ n, convolution q (series d) n = series f n)
    {n : ℕ} (hn : Fintype.card R ≤ n) :
    q (n+(Fintype.card R).factorial) = q n := by
  have he := convolution_cancel_normalized q (series (f*e)) (series d) hd (fun k => by
    rw [← series_mul, mul_assoc, hde, mul_one, hq])
  simpa only [he, series_expand, expand] using
    FiniteSpectralPeriod.exponential_sum_period (R := R) (fun b => (f*e).coeff b) id hn

/-- A normalized finite mode denominator over a prime-characteristic ring has
a polynomial inverse in the additive group algebra. -/
theorem normalized_sum_pow_prime {R ι : Type*} [CommRing R] [Nontrivial R]
    [Fintype ι] (p : ℕ) [CharP R p] (hp : p.Prime)
    (w b : ι → R) (hw : ∑ i, w i = 1) :
    (∑ i, single (b i) (w i)) ^ p = (1 : AddMonoidAlgebra R R) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (AddMonoidAlgebra R R) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by
      rw [AddMonoidAlgebra.natCast_def, CharP.cast_eq_zero R p, single_zero])
  rw [sum_pow_char p]
  simp only [single_pow, nsmul_eq_mul, CharP.cast_eq_zero R p, zero_mul]
  have h := map_sum (singleAddHom (R := R) (0 : R)) (fun i => w i ^ p) Finset.univ
  rw [← show (singleAddHom (R := R) (0 : R)) (∑ i, w i ^ p) =
      ∑ i, single 0 (w i ^ p) from h,
    ← sum_pow_char p, hw, one_pow, one_def]
  rfl

theorem prime_convolution_period {R ι κ : Type*} [CommRing R] [Nontrivial R]
    [Fintype R] [Fintype ι] [Fintype κ] (p : ℕ) [CharP R p]
    (hp : p.Prime) (q : ℕ → R) (w b : ι → R) (v c : κ → R)
    (hw : ∑ i, w i = 1)
    (hq : ∀ n, convolution q (expand w b) n = expand v c n)
    {n : ℕ} (hn : Fintype.card R ≤ n) :
    q (n+(Fintype.card R).factorial) = q n := by
  let d : AddMonoidAlgebra R R := ∑ i, single (b i) (w i)
  let f : AddMonoidAlgebra R R := ∑ i, single (c i) (v i)
  have he : d^(p-1) * d = 1 := by
    rw [← pow_succ, show p-1+1=p by have := hp.pos; omega]
    exact normalized_sum_pow_prime p hp w b hw
  have hs : ∀ (u z : ι → R) k, series (∑ i, single (z i) (u i)) k = expand u z k := by
    intro u z k
    simp [series, expand]
  have ht : ∀ k, series f k = expand v c k := by
    intro k
    simp [f, series, expand]
  apply quotient_period_of_algebra_unit q f d (d^(p-1)) he _ _ hn
  · rw [show series d 0 = expand w b 0 from hs _ _ _, expand]
    simpa using hw
  · intro k
    rw [show series d = expand w b from funext (hs _ _), ht k]
    exact hq k

/-- For coefficient rings killed by a prime power, a normalized finite mode
denominator is always invertible; no factorial or mode need be a unit. -/
theorem normalized_sum_unit_prime_power {R ι : Type*} [CommRing R] [Fintype ι]
    (p r : ℕ) (hp : p.Prime) (hz : ((p^r : ℕ) : R) = 0)
    (w b : ι → R) (hw : ∑ i, w i = 1) :
    IsUnit (∑ i, single (b i) (w i)) := by
  let A := AddMonoidAlgebra R R
  let d : A := ∑ i, single (b i) (w i)
  let I : Ideal A := Ideal.span {(p : A)}
  let π := Ideal.Quotient.mk I
  have hφ : π (d^(p^r)) = 1 := by
    rcases subsingleton_or_nontrivial (A ⧸ I) with hs | hn
    · exact Subsingleton.elim _ _
    have hzero : (p : A ⧸ I) = 0 := by
      rw [← map_natCast π, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 hzero
    have hz' : ∀ i, (p^r) • b i = 0 := fun i => by rw [nsmul_eq_mul, hz, zero_mul]
    change π ((∑ i, single (b i) (w i))^(p^r)) = 1
    rw [map_pow, map_sum, sum_pow_char_pow p]
    let ψ : R →+* A ⧸ I := π.comp (AddMonoidAlgebra.singleZeroRingHom (R := R) (M := R))
    calc
      _ = ∑ i, (ψ (w i))^(p^r) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← map_pow, show (single (b i) (w i) : A)^(p^r) =
          single 0 ((w i)^(p^r)) by
            exact (AddMonoidAlgebra.single_pow _ _ _).trans (congrArg (fun z => single z _) (hz' i)),
          ← map_pow]
        rfl
      _ = 1 := by rw [← sum_pow_char_pow p, ← map_sum, hw, map_one, one_pow]
  have hmem : d^(p^r) - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hφ, map_one, sub_self]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
  have hzA : (p : A)^r = 0 := by
    rw [← Nat.cast_pow, AddMonoidAlgebra.natCast_def, hz, single_zero]
  have hnil : IsNilpotent (d^(p^r) - 1) := ⟨r, by rw [hy, mul_pow, hzA, zero_mul]⟩
  have hu : IsUnit (d^(p^r)) := by
    simpa [add_comm] using hnil.isUnit_one_add
  exact (isUnit_pow_iff (pow_ne_zero _ hp.ne_zero)).mp hu

theorem prime_power_convolution_period {R ι κ : Type*} [CommRing R]
    [Fintype R] [Fintype ι] [Fintype κ] (p r : ℕ)
    (hp : p.Prime) (hz : ((p^r : ℕ) : R) = 0)
    (q : ℕ → R) (w b : ι → R) (v c : κ → R)
    (hw : ∑ i, w i = 1)
    (hq : ∀ n, convolution q (expand w b) n = expand v c n)
    {n : ℕ} (hn : Fintype.card R ≤ n) :
    q (n+(Fintype.card R).factorial) = q n := by
  let d : AddMonoidAlgebra R R := ∑ i, single (b i) (w i)
  let f : AddMonoidAlgebra R R := ∑ i, single (c i) (v i)
  obtain ⟨u, hu⟩ : IsUnit d := normalized_sum_unit_prime_power p r hp hz w b hw
  have he : (↑u⁻¹ : AddMonoidAlgebra R R) * d = 1 := by rw [← hu]; exact u.inv_val
  have hd : series d = expand w b := by funext k; simp [d, series, expand]
  have hf : series f = expand v c := by funext k; simp [f, series, expand]
  apply quotient_period_of_algebra_unit q f d _ he _ _ hn
  · rw [hd]; simpa [expand] using hw
  · intro k; rw [hd, hf]; exact hq k

/-- The normalized quotient exists and has a finite exponential expansion. -/
theorem prime_power_quotient_exists {R ι κ : Type*} [CommRing R]
    [Fintype R] [Fintype ι] [Fintype κ] (p r : ℕ)
    (hp : p.Prime) (hz : ((p^r : ℕ) : R) = 0)
    (w b : ι → R) (v c : κ → R) (hw : ∑ i, w i = 1) :
    ∃! q : ℕ → R, (∀ n, convolution q (expand w b) n = expand v c n) ∧
      ∃ weights : R → R, q = expand weights id := by
  let d : AddMonoidAlgebra R R := ∑ i, single (b i) (w i)
  let f : AddMonoidAlgebra R R := ∑ i, single (c i) (v i)
  obtain ⟨u, hu⟩ : IsUnit d := normalized_sum_unit_prime_power p r hp hz w b hw
  let e : AddMonoidAlgebra R R := ↑u⁻¹
  have he : e * d = 1 := by rw [← hu]; exact u.inv_val
  have hd : series d = expand w b := by funext k; simp [d, series, expand]
  have hf : series f = expand v c := by funext k; simp [f, series, expand]
  have hq (n : ℕ) : convolution (series (f*e)) (expand w b) n = expand v c n := by
    rw [← hd, ← series_mul, mul_assoc, he, mul_one, hf]
  refine ⟨series (f*e), ⟨hq, ⟨(f*e).coeff, funext (series_expand _)⟩⟩, ?_⟩
  intro q h
  apply convolution_cancel_normalized q (series (f*e)) (expand w b)
  · simpa [expand] using hw
  · intro n; exact (h.1 n).trans (hq n).symm

#print axioms series_mul
#print axioms series_expand
#print axioms quotient_period_of_algebra_unit
#print axioms normalized_sum_pow_prime
#print axioms prime_convolution_period
#print axioms normalized_sum_unit_prime_power
#print axioms prime_power_convolution_period
#print axioms prime_power_quotient_exists

end APEX.PXP.HurwitzGroupAlgebra
