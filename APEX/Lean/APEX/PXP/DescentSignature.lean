import APEX.PXP.HurwitzPeriodicity

/-!
# APEX-PXP-18: modular periodicity for ultimately periodic descent signatures

Let `D ⊆ ℕ_{>0}` be ultimately periodic.  The signed cut numbers

  `B 0 = 0`,  `B n = 1 - ∑_{0<k<n, k ∈ D} (n choose k) B k`   (n ≥ 1)

satisfy `B n = (-1)^{|D ∩ [1,n)|} A n`, where `A n` is the number of permutations
of `{1,…,n}` whose descent set is exactly `D ∩ [1,n)` (classical inclusion–exclusion,
MacMahon; Stanley EC1 §1.4).  We prove, for every modulus `m > 0`, that `B n mod m`
and `(-1)^{|D ∩ [1,n)|} B n mod m` are eventually periodic.

Proof: residue filtering turns the recurrence into a square linear system
`M F = g` over the Hurwitz ring `H(ℤ/m)`, whose entries are linear-recurrent and
whose constant coefficient matrix is the identity.  Cramer/adjugate gives
`det M • F = adj M • g`; `det M` has constant term `1`, hence `(det M)^m = 1`
(`hpow_modulus`), and every `F_j` is a product of recognizable sequences.

No `sorry`, no custom axioms.
-/

namespace APEX.PXP.DescentSignature

open Finset Matrix
open APEX.PXP.HurwitzPeriodicity

/-! ## The Hurwitz ring as a commutative ring -/

/-- Type synonym for sequences carrying the Hurwitz (binomial convolution) product. -/
def Hur (R : Type) [CommRing R] : Type := ℕ → R

namespace Hur
variable {R : Type} [CommRing R]

instance : AddCommGroup (Hur R) := inferInstanceAs (AddCommGroup (ℕ → R))
instance : Module R (Hur R) := inferInstanceAs (Module R (ℕ → R))

/-- View a Hurwitz element as a plain sequence. -/
def toSeq (a : Hur R) : Seq R := a
/-- View a plain sequence as a Hurwitz element. -/
def ofSeq (a : Seq R) : Hur R := a

instance : CommRing (Hur R) :=
  { (inferInstance : AddCommGroup (Hur R)) with
    mul := fun a b => ofSeq (hmul (toSeq a) (toSeq b))
    one := ofSeq hunit
    mul_assoc := fun a b c => hmul_assoc a b c
    one_mul := fun a => hunit_hmul a
    mul_one := fun a => hmul_hunit a
    left_distrib := fun a b c => hmul_add_right a b c
    right_distrib := fun a b c => hmul_add_left a b c
    zero_mul := fun a => hmul_zero_left a
    mul_zero := fun a => hmul_zero_right a
    mul_comm := fun a b => hmul_comm a b }

theorem mul_def (a b : Hur R) : a * b = ofSeq (hmul (toSeq a) (toSeq b)) := rfl
theorem one_def : (1 : Hur R) = ofSeq hunit := rfl
@[simp] theorem add_apply (a b : Hur R) (n : ℕ) : (a + b) n = a n + b n := rfl
@[simp] theorem sub_apply (a b : Hur R) (n : ℕ) : (a - b) n = a n - b n := rfl
@[simp] theorem neg_apply (a : Hur R) (n : ℕ) : (-a) n = -a n := rfl
@[simp] theorem zero_apply (n : ℕ) : (0 : Hur R) n = 0 := rfl
@[simp] theorem smul_apply (c : R) (a : Hur R) (n : ℕ) : (c • a) n = c * a n := rfl
@[simp] theorem one_apply (n : ℕ) : (1 : Hur R) n = if n = 0 then 1 else 0 := rfl

theorem sum_apply {ι : Type} (s : Finset ι) (f : ι → Hur R) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, add_apply, ih]

theorem pow_eq_hpow (a : Hur R) (n : ℕ) : a ^ n = ofSeq (hpow (toSeq a) n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; rfl

/-- Constant coefficient as a ring homomorphism. -/
def eval0 : Hur R →+* R where
  toFun a := a 0
  map_one' := by simp [hunit]
  map_mul' a b := hmul_at_zero a b
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem eval0_apply (a : Hur R) : eval0 a = a 0 := rfl

end Hur

open Hur

/-! ## Recognizable sequences form a subring -/

section Rec
variable {R : Type} [CommRing R]

/-- A linear combination of the states of a model is recognizable. -/
theorem recognizable_comb {ι : Type} [Fintype ι] (A : Model R ι) (w : ι → R) :
    Recognizable (∑ i, w i • A.seq i) := by
  classical
  refine ⟨Option ι, inferInstance, {
    seq := fun o => match o with
      | none => ∑ i, w i • A.seq i
      | some i => A.seq i
    step := fun o p => match o, p with
      | none, none => 0
      | none, some j => ∑ i, w i * A.step i j
      | some _, none => 0
      | some i, some j => A.step i j
    law := ?_ }, none, rfl⟩
  intro o n
  cases o with
  | none =>
    simp only [Fintype.sum_option, zero_mul, zero_add]
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, A.law, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    ring
  | some i =>
    simp only [Fintype.sum_option, zero_mul, zero_add]
    exact A.law i n

theorem recognizable_iff_comb (a : Seq R) :
    Recognizable a ↔ ∃ (ι : Type) (_ : Fintype ι) (A : Model R ι) (w : ι → R),
      a = ∑ i, w i • A.seq i := by
  classical
  constructor
  · rintro ⟨ι, hi, A, i, rfl⟩
    let _ := hi
    refine ⟨ι, hi, A, fun j => if j = i then 1 else 0, ?_⟩
    simp [ite_smul]
  · rintro ⟨ι, hi, A, w, rfl⟩
    let _ := hi
    exact recognizable_comb A w

/-- Direct sum of two models. -/
def sumModel {ι κ : Type} [Fintype ι] [Fintype κ] (A : Model R ι) (B : Model R κ) :
    Model R (ι ⊕ κ) where
  seq := fun o => match o with
    | Sum.inl i => A.seq i
    | Sum.inr j => B.seq j
  step := fun o p => match o, p with
    | Sum.inl i, Sum.inl j => A.step i j
    | Sum.inr i, Sum.inr j => B.step i j
    | _, _ => 0
  law := by
    intro o n
    cases o with
    | inl i => simpa [Fintype.sum_sum_type] using A.law i n
    | inr i => simpa [Fintype.sum_sum_type] using B.law i n

theorem recognizable_add {a b : Seq R} (ha : Recognizable a) (hb : Recognizable b) :
    Recognizable (a + b) := by
  classical
  obtain ⟨ι, hi, A, w, rfl⟩ := (recognizable_iff_comb a).1 ha
  obtain ⟨κ, hk, B, v, rfl⟩ := (recognizable_iff_comb b).1 hb
  let _ := hi; let _ := hk
  have := recognizable_comb (sumModel A B) (fun o => match o with
    | Sum.inl i => w i
    | Sum.inr j => v j)
  simpa [Fintype.sum_sum_type, sumModel] using this

theorem recognizable_smul (c : R) {a : Seq R} (ha : Recognizable a) :
    Recognizable (c • a) := by
  classical
  obtain ⟨ι, hi, A, w, rfl⟩ := (recognizable_iff_comb a).1 ha
  let _ := hi
  have := recognizable_comb A (fun i => c * w i)
  simpa [Finset.smul_sum, smul_smul] using this

theorem recognizable_zero : Recognizable (0 : Seq R) := by
  simpa using recognizable_smul (0 : R) (recognizable_unit (R := R))

/-- Recognizable sequences, as a subring of the Hurwitz ring. -/
def recSubring (R : Type) [CommRing R] : Subring (Hur R) where
  carrier := {a | Recognizable (toSeq a)}
  mul_mem' := fun ha hb => recognizable_mul ha hb
  one_mem' := recognizable_unit
  add_mem' := fun ha hb => recognizable_add ha hb
  zero_mem' := recognizable_zero
  neg_mem' := fun {a} ha => by
    have h := recognizable_smul (-1 : R) ha
    show Recognizable (toSeq (-a))
    convert h using 1
    funext n
    change -(a n) = (-1 : R) * a n
    ring

theorem mem_recSubring {a : Hur R} : a ∈ recSubring R ↔ Recognizable (toSeq a) := Iff.rfl

end Rec

/-! ## Cramer's rule in the Hurwitz ring modulo m -/

section Cramer

/-- **Matrix quotient theorem.** Over `ℤ/m`, a solution of a square linear system
`M F = g` in the Hurwitz ring, with recognizable data and `M(0) = I`, has
eventually periodic components. -/
theorem matrix_quotient_periodic (m : ℕ) [NeZero m] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Hur (ZMod m))) (g F : ι → Hur (ZMod m))
    (hM : ∀ i j, Recognizable (toSeq (M i j))) (hg : ∀ i, Recognizable (toSeq (g i)))
    (h0 : ∀ i j, (M i j) 0 = if i = j then 1 else 0)
    (hMF : M *ᵥ F = g) (j : ι) : EventuallyPeriodic (toSeq (F j)) := by
  classical
  let S := recSubring (ZMod m)
  let M' : Matrix ι ι S := fun i k => ⟨M i k, hM i k⟩
  have hMap : M'.map S.subtype = M := by ext i k; rfl
  have hdet : M.det ∈ S := by
    have h := RingHom.map_det S.subtype M'
    rw [← hMap]
    change (S.subtype.mapMatrix M').det ∈ S
    rw [← h]; exact (M'.det).2
  have hadj (i k : ι) : M.adjugate i k ∈ S := by
    have h := RingHom.map_adjugate S.subtype M'
    rw [← hMap]
    change (S.subtype.mapMatrix M').adjugate i k ∈ S
    rw [← h]; exact (M'.adjugate i k).2
  -- constant term of the determinant
  have hdet0 : (M.det) 0 = 1 := by
    have h := RingHom.map_det (eval0 (R := ZMod m)) M
    have hI : (eval0 (R := ZMod m)).mapMatrix M = 1 := by
      ext i k; simp [Matrix.one_apply, h0]
    simpa [hI] using h
  -- Cramer
  have hcr : M.det • F = M.adjugate *ᵥ g := by
    rw [← hMF, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hpow : M.det ^ m = 1 := by
    rw [pow_eq_hpow]
    exact hpow_modulus m (Nat.pos_of_ne_zero (NeZero.ne m)) _ hdet0
  have hF : F j = M.det ^ (m - 1) * (M.adjugate *ᵥ g) j := by
    have hj := congrFun hcr j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    rw [← hj, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m)),
      hpow, one_mul]
  have hmem : F j ∈ S := by
    rw [hF]
    refine S.mul_mem (S.pow_mem hdet _) ?_
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem (fun k _ => S.mul_mem (hadj j k) (hg k))
  exact eventuallyPeriodic_of_recognizable hmem

end Cramer

/-! ## Ultimately periodic signatures -/

section Signature
variable (D : ℕ → Prop) [DecidablePred D]

/-- `D` is ultimately periodic. -/
def UltPeriodic : Prop := ∃ K L : ℕ, 0 < L ∧ ∀ k, K ≤ k → (D (k + L) ↔ D k)

variable {D}

theorem per_shift {K L : ℕ} (h : ∀ k, K ≤ k → (D (k + L) ↔ D k)) {k : ℕ} (hk : K ≤ k)
    (t : ℕ) : D (k + L * t) ↔ D k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]

theorem per_congr {K L : ℕ} (h : ∀ k, K ≤ k → (D (k + L) ↔ D k)) {x y : ℕ}
    (hx : K ≤ x) (hy : K ≤ y) (hxy : x % L = y % L) : D x ↔ D y := by
  have ex : x + L * (y / L) = y + L * (x / L) := by
    have h1 := Nat.mod_add_div x L
    have h2 := Nat.mod_add_div y L
    omega
  rw [← per_shift h hx (y / L), ex, per_shift h hy]

end Signature

/-! ## The residue-filtered linear system -/

section System
variable {R : Type} [CommRing R]
variable (D : ℕ → Prop) [DecidablePred D] (b : ℕ → R) (K L : ℕ) (hL : 0 < L)

/-- Residue of `k` modulo `L`. -/
def res (k : ℕ) : Fin L := ⟨k % L, Nat.mod_lt _ hL⟩

/-- Kernel sequences: `1` exactly at positive `t` with `i + t ≡ j (mod L)`. -/
def Kq (i j : Fin L) : Hur R :=
  ofSeq fun t => if 0 < t ∧ (i.val + t) % L = j.val then 1 else 0

/-- The purely periodic part of the signature, by residue. -/
abbrev Sres (s : Fin L) : Prop := D (s.val + L * K)

/-- Residue components of the signed cut sequence (`0` at index `0`). -/
def Fq (j : Fin L) : Hur R := ofSeq fun n => if 0 < n ∧ n % L = j.val then b n else 0

/-- Hurwitz monomial at index `k`. -/
def Hq (k : ℕ) : Hur R := ofSeq fun t => if t = k then 1 else 0

/-- Correction coefficients at the finitely many pre-periodic positions. -/
def corr (k : ℕ) : R := (if D k then 1 else 0) - (if Sres D K L (res L hL k) then 1 else 0)

/-- Right-hand side of the system. -/
def gq (j : Fin L) : Hur R :=
  Kq L ⟨0, hL⟩ j - ∑ k ∈ range K,
    (corr D K L hL k * b k) • (Hq k * Kq L (res L hL k) j)

/-- System matrix `M = I + N` with `N(0) = 0`. -/
def Mq (j s : Fin L) : Hur R := (if j = s then 1 else 0) + (if Sres D K L s then Kq L s j else 0)

variable {L}

theorem KF_apply (s j : Fin L) (n : ℕ) :
    (Kq L s j * Fq b L s : Hur R) n = if n % L = j.val then
      ∑ k ∈ range n, (if 0 < k ∧ k % L = s.val then (n.choose k : R) * b k else 0) else 0 := by
  rw [mul_comm, Hur.mul_def]
  change hmul (toSeq (Fq b L s)) (toSeq (Kq L s j)) n = _
  rw [hmul_choose, sum_range_succ]
  have hlast : ((n.choose n : ℕ) : R) * toSeq (Fq b L s) n * toSeq (Kq L s j) (n - n) = 0 := by
    simp [toSeq, Kq, ofSeq]
  rw [hlast, add_zero]
  by_cases hn : n % L = j.val
  · rw [if_pos hn]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' := mem_range.mp hk
    simp only [toSeq, Fq, Kq, ofSeq]
    by_cases hc : 0 < k ∧ k % L = s.val
    · have h3 : 0 < n - k ∧ (s.val + (n - k)) % L = j.val :=
        ⟨by omega, by rw [← hc.2, Nat.mod_add_mod, show k + (n - k) = n by omega, hn]⟩
      rw [if_pos hc, if_pos hc, if_pos h3]; ring
    · rw [if_neg hc, if_neg hc]; ring
  · rw [if_neg hn]
    refine sum_eq_zero (fun k hk => ?_)
    have hk' := mem_range.mp hk
    simp only [toSeq, Fq, Kq, ofSeq]
    by_cases hc : 0 < k ∧ k % L = s.val
    · have h3 : ¬ (0 < n - k ∧ (s.val + (n - k)) % L = j.val) := by
        rintro ⟨-, h2⟩
        apply hn
        rw [← h2, ← hc.2, Nat.mod_add_mod, show k + (n - k) = n by omega]
      rw [if_pos hc, if_neg h3]; ring
    · rw [if_neg hc]; ring

theorem HK_apply (k : ℕ) (j : Fin L) (n : ℕ) :
    (Hq k * Kq L (res L hL k) j : Hur R) n =
      if k < n ∧ n % L = j.val then (n.choose k : R) else 0 := by
  rw [Hur.mul_def]
  change hmul (toSeq (Hq k)) (toSeq (Kq L (res L hL k) j)) n = _
  rw [hmul_choose, Finset.sum_eq_single k]
  · show ((n.choose k : ℕ) : R) * (if k = k then (1:R) else 0) *
        (if 0 < n - k ∧ (k % L + (n - k)) % L = j.val then (1:R) else 0) = _
    rw [if_pos rfl, mul_one]
    by_cases h : k < n ∧ n % L = j.val
    · have h3 : 0 < n - k ∧ (k % L + (n - k)) % L = j.val :=
        ⟨by omega, by rw [Nat.mod_add_mod, show k + (n - k) = n by omega, h.2]⟩
      rw [if_pos h3, if_pos h, mul_one]
    · rw [if_neg h]
      by_cases hkn : k < n
      · have h3 : ¬ (0 < n - k ∧ (k % L + (n - k)) % L = j.val) := by
          rintro ⟨-, h2⟩
          apply h
          refine ⟨hkn, ?_⟩
          rw [← h2, Nat.mod_add_mod, show k + (n - k) = n by omega]
        rw [if_neg h3, mul_zero]
      · rw [if_neg (by omega), mul_zero]
  · intro i _ hik
    show ((n.choose i : ℕ) : R) * (if i = k then (1:R) else 0) * _ = 0
    rw [if_neg hik]; ring
  · intro hk
    have hk' : n < k := by simp at hk; omega
    show ((n.choose k : ℕ) : R) * _ * _ = 0
    rw [Nat.choose_eq_zero_of_lt hk']; ring

/-- The signed cut recurrence. -/
def IsCut (b : ℕ → R) : Prop :=
  b 0 = 0 ∧ ∀ n, 0 < n →
    b n = 1 - ∑ k ∈ range n, if 0 < k ∧ D k then (n.choose k : R) * b k else 0

variable {D b K}

/-- The recurrence is equivalent to the residue-filtered Hurwitz system. -/
theorem system_eq (hper : ∀ k, K ≤ k → (D (k + L) ↔ D k)) (hb : IsCut D b) :
    (Matrix.of (Mq D K L) : Matrix (Fin L) (Fin L) (Hur R)) *ᵥ (Fq b L) = gq D b K L hL := by
  classical
  funext j
  apply funext
  intro n
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Mq, add_mul, ite_mul, one_mul,
    zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [Hur.add_apply, Hur.sum_apply]
  simp only [gq, Hur.sub_apply, Hur.sum_apply, Hur.smul_apply, HK_apply (hL := hL)]
  have hite (s : Fin L) : (if Sres D K L s then Kq L s j * Fq b L s else 0 : Hur R) n =
      if Sres D K L s then (Kq L s j * Fq b L s : Hur R) n else 0 := by
    split_ifs <;> rfl
  simp only [hite, KF_apply]
  simp only [Kq, Fq, ofSeq, Nat.zero_add]
  by_cases hn : n % L = j.val
  swap
  · simp [hn]
  by_cases h0 : n = 0
  · subst h0
    simp
    exact Finset.sum_eq_zero (fun x _ => by by_cases h1 : Sres D K L x <;> by_cases h2 : (0:ℕ) = (j:ℕ) <;> simp [h1, h2])
  have hpos : 0 < n := Nat.pos_of_ne_zero h0
  simp only [hn, and_true, if_true, hpos, true_and, ite_true]
  -- swap the double sum
  have hswap : (∑ s : Fin L, if Sres D K L s then
      ∑ k ∈ range n, (if 0 < k ∧ k % L = s.val then (n.choose k : R) * b k else 0) else 0) =
      ∑ k ∈ range n, if 0 < k ∧ Sres D K L (res L hL k) then (n.choose k : R) * b k else 0 := by
    rw [show (∑ s : Fin L, if Sres D K L s then
        ∑ k ∈ range n, (if 0 < k ∧ k % L = s.val then (n.choose k : R) * b k else 0) else 0) =
        ∑ s : Fin L, ∑ k ∈ range n,
          (if Sres D K L s ∧ 0 < k ∧ k % L = s.val then (n.choose k : R) * b k else 0) by
      refine sum_congr rfl (fun s _ => ?_)
      split_ifs with hs
      · refine sum_congr rfl (fun k _ => ?_)
        simp [hs]
      · simp [hs]]
    rw [sum_comm]
    refine sum_congr rfl (fun k _ => ?_)
    rw [sum_eq_single (res L hL k)]
    · simp only [res]
      by_cases hk : 0 < k
      · simp [hk]
      · simp [hk]
    · intro s _ hs
      rw [if_neg]
      rintro ⟨-, -, h⟩
      apply hs
      ext; simp [res, h]
    · simp
  rw [hswap]
  -- move the correction sum to range n
  have hcorr : (∑ k ∈ range K, corr D K L hL k * b k *
      (if k < n then (n.choose k : R) else 0)) =
      ∑ k ∈ range n, if k < K then corr D K L hL k * b k * (n.choose k : R) else 0 := by
    have e1 : (∑ k ∈ range K, corr D K L hL k * b k * (if k < n then (n.choose k : R) else 0)) =
        ∑ k ∈ (range K).filter (· < n), corr D K L hL k * b k * (n.choose k : R) := by
      rw [sum_filter]; refine sum_congr rfl (fun k _ => ?_); split_ifs <;> simp
    have e2 : (∑ k ∈ range n, if k < K then corr D K L hL k * b k * (n.choose k : R) else 0) =
        ∑ k ∈ (range n).filter (· < K), corr D K L hL k * b k * (n.choose k : R) := by
      rw [sum_filter]
    rw [e1, e2]
    congr 1
    ext k; simp; omega
  have hcorr' : (∑ k ∈ range K, corr D K L hL k * b k *
      (if k < n then (n.choose k : R) else 0)) =
      ∑ k ∈ range K, corr D K L hL k * b k * (if k < n ∧ n % L = j.val then (n.choose k : R) else 0) := by
    refine sum_congr rfl (fun k _ => ?_); simp [hn]
  rw [hcorr, hb.2 n hpos]
  -- termwise identity
  have hterm : ∀ k ∈ range n,
      (if 0 < k ∧ D k then (n.choose k : R) * b k else 0) =
      (if 0 < k ∧ Sres D K L (res L hL k) then (n.choose k : R) * b k else 0) +
      (if k < K then corr D K L hL k * b k * (n.choose k : R) else 0) := by
    intro k _
    by_cases hk0 : k = 0
    · subst hk0; simp [hb.1]
    have hk : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hkK : k < K
    · simp only [hk, true_and, hkK, if_true, corr]
      split_ifs <;> ring
    · have hiff : D k ↔ Sres D K L (res L hL k) := by
        unfold Sres res
        refine per_congr hper (by omega) ?_ ?_
        · have : K ≤ L * K := Nat.le_mul_of_pos_left K hL
          omega
        · simp [Nat.add_mul_mod_self_left, Nat.mod_mod]
      simp only [hk, true_and, hkK, if_false, add_zero, hiff]
  rw [sum_congr rfl hterm, sum_add_distrib]
  ring

end System

/-! ## Main theorem -/

section Main
variable {D : ℕ → Prop} [DecidablePred D]

theorem recognizable_Kq {R : Type} [CommRing R] {L : ℕ} (hL : 0 < L) (i j : Fin L) :
    Recognizable (toSeq (Kq (R := R) L i j)) := by
  classical
  apply recognizable_of_recurrence
  refine ⟨L+1, by omega, fun t => if t = ⟨1, by omega⟩ then 1 else 0, ?_⟩
  intro n
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  simp only [toSeq, Kq, ofSeq]
  have : (i.val + (n + (L + 1))) % L = (i.val + (n + 1)) % L := by
    rw [show i.val + (n + (L + 1)) = i.val + (n + 1) + L by omega, Nat.add_mod_right]
  rw [this]
  simp

theorem recognizable_Hq {R : Type} [CommRing R] (k : ℕ) :
    Recognizable (toSeq (Hq (R := R) k)) := by
  apply recognizable_of_recurrence
  refine ⟨k+1, by omega, fun _ => 0, ?_⟩
  intro n
  simp [toSeq, Hq, ofSeq]
  omega

theorem eventuallyPeriodic_mul {α : Type} {a : ℕ → α} {N T : ℕ}
    (h : ∀ n, N ≤ n → a (n + T) = a n) (c : ℕ) : ∀ n, N ≤ n → a (n + T * c) = a n := by
  induction c with
  | zero => intro n _; simp
  | succ c ih =>
    intro n hn
    rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih n hn]

/-- **Theorem (APEX-PXP-18).** For an ultimately periodic signature `D` and every
modulus `m > 0`, any solution of the signed cut recurrence in `ℤ/m` is eventually
periodic, with a period divisible by the period of `D`. -/
theorem isCut_eventuallyPeriodic (m : ℕ) [NeZero m] (hD : UltPeriodic D)
    (b : ℕ → ZMod m) (hb : IsCut D b) :
    ∃ K L N P : ℕ, 0 < L ∧ (∀ k, K ≤ k → (D (k + L) ↔ D k)) ∧ 0 < P ∧ L ∣ P ∧
      ∀ n, N ≤ n → b (n + P) = b n := by
  classical
  obtain ⟨K, L, hL, hper⟩ := hD
  have hsys := system_eq (D := D) (b := b) (K := K) hL hper hb
  have hP : ∀ j : Fin L, EventuallyPeriodic (toSeq (Fq b L j)) := by
    intro j
    refine matrix_quotient_periodic m (Matrix.of (Mq D K L)) (gq D b K L hL) (Fq b L)
      ?_ ?_ ?_ hsys j
    · intro i s
      simp only [Matrix.of_apply, Mq]
      refine (recSubring (ZMod m)).add_mem ?_ ?_
      · split_ifs
        · exact (recSubring (ZMod m)).one_mem
        · exact (recSubring (ZMod m)).zero_mem
      · split_ifs
        · exact recognizable_Kq hL s i
        · exact (recSubring (ZMod m)).zero_mem
    · intro i
      refine (recSubring (ZMod m)).sub_mem (recognizable_Kq hL _ _) ?_
      refine (recSubring (ZMod m)).sum_mem (fun k _ => ?_)
      exact recognizable_smul _ ((recSubring (ZMod m)).mul_mem (recognizable_Hq k)
        (recognizable_Kq hL _ _))
    · intro i s
      simp only [Matrix.of_apply, Mq, Hur.add_apply, Kq, ofSeq]
      split_ifs <;> simp_all
  choose N T hT hper' using hP
  let P := L * ∏ j, T j
  have hPpos : 0 < P := Nat.mul_pos hL (Finset.prod_pos (fun j _ => hT j))
  refine ⟨K, L, 1 + ∑ j, N j, P, hL, hper, hPpos, dvd_mul_right _ _, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hres : (n + P) % L = n % L := by
    simp [P, Nat.add_mul_mod_self_left]
  have key : ∀ j : Fin L, Fq b L j (n + P) = Fq b L j n := by
    intro j
    obtain ⟨c, hc⟩ : T j ∣ P := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem T (mem_univ j)) L
    have hNj : N j ≤ n := by
      have := Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) (mem_univ j)
      omega
    rw [hc]
    exact eventuallyPeriodic_mul (hper' j) c n hNj
  have := key (res L hL n)
  simp only [Fq, ofSeq, res, hres] at this
  simpa [hn0, show 0 < n + P by omega] using this

/-- Number of required descents below `n`. -/
def cutCount (D : ℕ → Prop) [DecidablePred D] (n : ℕ) : ℕ :=
  ∑ k ∈ range n, if 0 < k ∧ D k then 1 else 0

theorem cutCount_shift {K L : ℕ} (hper : ∀ k, K ≤ k → (D (k + L) ↔ D k)) {n Q : ℕ}
    (hn : K ≤ n) (hn0 : 0 < n) (hQ : L ∣ Q) :
    cutCount D (n + Q + Q) = cutCount D n + 2 * (∑ k ∈ Ico n (n + Q), if D k then 1 else 0) := by
  obtain ⟨t, rfl⟩ := hQ
  unfold cutCount
  rw [← sum_range_add_sum_Ico _ (show n ≤ n + L * t + L * t by omega),
    ← sum_Ico_consecutive _ (show n ≤ n + L * t by omega) (show n + L * t ≤ n + L * t + L * t by omega)]
  have h1 : (∑ k ∈ Ico (n + L * t) (n + L * t + L * t), if 0 < k ∧ D k then 1 else 0) =
      ∑ k ∈ Ico n (n + L * t), if D k then 1 else 0 := by
    rw [← sum_Ico_add' (fun k => if 0 < k ∧ D k then 1 else 0) n (n + L * t) (L * t)]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' := (mem_Ico.mp hk).1
    have : D (k + L * t) ↔ D k := per_shift hper (by omega) t
    simp [this, show 0 < k + L * t by omega]
  have h2 : (∑ k ∈ Ico n (n + L * t), if 0 < k ∧ D k then 1 else 0) =
      ∑ k ∈ Ico n (n + L * t), if D k then 1 else 0 := by
    refine sum_congr rfl (fun k hk => ?_)
    have hk' := (mem_Ico.mp hk).1
    simp [show 0 < k by omega]
  rw [h1, h2]; ring

/-- **Corollary.** The descent-signature counts `A n = (-1)^{cutCount D n} B n`
(classically, the number of permutations of `[n]` with descent set `D ∩ [1,n)`)
are eventually periodic modulo every `m > 0`. -/
theorem signed_eventuallyPeriodic (m : ℕ) [NeZero m] (hD : UltPeriodic D)
    (b : ℕ → ZMod m) (hb : IsCut D b) :
    EventuallyPeriodic (fun n => ((-1 : ZMod m) ^ cutCount D n) * b n) := by
  obtain ⟨K, L, N, P, hL, hper, hP, hLP, hb'⟩ := isCut_eventuallyPeriodic m hD b hb
  refine ⟨N + K + 1, P + P, by omega, fun n hn => ?_⟩
  have hc := cutCount_shift (D := D) hper (n := n) (Q := P) (by omega) (by omega) hLP
  show (-1 : ZMod m) ^ cutCount D (n + (P + P)) * b (n + (P + P)) = _
  rw [← Nat.add_assoc, hc, hb' (n + P) (by omega), hb' n (by omega), pow_add, pow_mul]
  simp

/-- Integer signed cut numbers `B n` of a signature `D`. -/
def signedCut (D : ℕ → Prop) [DecidablePred D] : ℕ → ℤ
  | 0 => 0
  | n+1 => 1 - ∑ k : Fin (n+1),
      if 0 < k.val ∧ D k.val then (((n+1).choose k.val : ℕ) : ℤ) * signedCut D k.val else 0

theorem signedCut_isCut (m : ℕ) : IsCut D (fun n => (signedCut D n : ZMod m)) := by
  refine ⟨by simp [signedCut], fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  show (signedCut D (n+1) : ZMod m) = _
  rw [signedCut]
  push_cast
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k => if 0 < k ∧ D k then
    (((n+1).choose k : ℕ) : ZMod m) * (signedCut D k : ZMod m) else 0) (n+1)]

/-- **Main theorem (integer form).** For every ultimately periodic signature `D` and
every `m > 0`, the numbers `(-1)^{|D ∩ [1,n)|} B n` — classically, the number of
permutations of `[n]` with descent set exactly `D ∩ [1,n)` — are eventually
periodic modulo `m`. -/
theorem descentCounts_eventuallyPeriodic (m : ℕ) (hm : 0 < m) (hD : UltPeriodic D) :
    EventuallyPeriodic (fun n => ((((-1 : ℤ) ^ cutCount D n) * signedCut D n : ℤ) : ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  have h := signed_eventuallyPeriodic m hD _ (signedCut_isCut (D := D) m)
  simpa using h

end Main

end APEX.PXP.DescentSignature

#print axioms APEX.PXP.DescentSignature.matrix_quotient_periodic
#print axioms APEX.PXP.DescentSignature.system_eq
#print axioms APEX.PXP.DescentSignature.isCut_eventuallyPeriodic
#print axioms APEX.PXP.DescentSignature.signed_eventuallyPeriodic
#print axioms APEX.PXP.DescentSignature.descentCounts_eventuallyPeriodic

-- Sanity check (not part of any proof): up-up-down-down signature, lengths 3, 7, 11
-- give the first terms 1, 71, 45541 of OEIS A131454.
#eval (List.range 3).map fun n =>
  ((-1 : ℤ) ^ APEX.PXP.DescentSignature.cutCount (fun k => k % 4 = 3 ∨ k % 4 = 0) (4*n+3)) *
    APEX.PXP.DescentSignature.signedCut (fun k => k % 4 = 3 ∨ k % 4 = 0) (4*n+3)
