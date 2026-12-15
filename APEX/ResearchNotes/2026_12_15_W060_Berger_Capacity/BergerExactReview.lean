namespace BergerCapacity

theorem sumBelow_strict_review {f g : Nat → Nat} (h : ∀ i, f i ≤ g i)
    (i : Nat) (hs : f i < g i) : ∀ n, i < n → sumBelow f n < sumBelow g n
  | 0, hi => by omega
  | n+1, hi => by
    simp only [sumBelow]
    by_cases he : i = n
    · have h0 := sumBelow_mono h n
      rw [he] at hs
      omega
    · have h0 := sumBelow_strict_review h i hs n (by omega)
      have h1 := h n
      omega

theorem modeW_mono_review {d a b L : Nat} (hab : a ≤ b) (k j : Nat) :
    modeW d b L k j ≤ modeW d a L k j := by
  unfold modeW
  have hm := Nat.mul_le_mul_right (hopfQ k j * hopfQ k j) hab
  by_cases h : d * (k * (k + 2)) + b * (hopfQ k j * hopfQ k j) ≤ L
  · have h' : d * (k * (k + 2)) + a * (hopfQ k j * hopfQ k j) ≤ L := by omega
    simp [h, h']
  · simp [h]

theorem level_mono_review {d a b L : Nat} (hab : a ≤ b) (k : Nat) :
    level d b L k ≤ level d a L k := by
  unfold level
  exact sumBelow_mono (fun j => modeW_mono_review hab k j) (k+1)

theorem modeW_same_onset_review {d a b L k j : Nat}
    (hL : L < 3*d+a) (hab : a ≤ b) (hj : j ≤ k) :
    modeW d a L k j = modeW d b L k j := by
  by_cases hq : hopfQ k j = 0
  · simp [modeW, hq]
  · have hk : 1 ≤ k := by
      by_cases hk0 : k = 0
      · have hj0 : j = 0 := by omega
        subst k
        subst j
        simp [hopfQ] at hq
      · omega
    have h3 : 3 ≤ k*(k+2) := by
      have h1 := Nat.mul_le_mul_left k (show 3 ≤ k+2 by omega)
      have h2 := Nat.mul_le_mul_right 3 hk
      omega
    have hd : 3*d ≤ d*(k*(k+2)) := by
      have h1 := Nat.mul_le_mul_left d h3
      simpa [Nat.mul_comm] using h1
    have hq1 : 1 ≤ hopfQ k j * hopfQ k j := Nat.mul_pos (by omega) (by omega)
    have ha : a ≤ a*(hopfQ k j * hopfQ k j) := by
      have h1 := Nat.mul_le_mul_left a hq1
      simpa using h1
    have hb : b ≤ b*(hopfQ k j * hopfQ k j) := by
      have h1 := Nat.mul_le_mul_left b hq1
      simpa using h1
    have han : ¬ (d*(k*(k+2)) + a*(hopfQ k j * hopfQ k j) ≤ L) := by omega
    have hbn : ¬ (d*(k*(k+2)) + b*(hopfQ k j * hopfQ k j) ≤ L) := by omega
    simp [modeW, han, hbn]

theorem cap_exact_onset_review {d a L P : Nat} (hd : 1 ≤ d)
    (hP : ∀ l, l < P ↔ d*((2*l)*(2*l+2)) ≤ L) :
    cap d a L = P*P ↔ L < 3*d+a := by
  let b := a+L+1
  have hab : a ≤ b := by dsimp [b]; omega
  have hLb : L < b := by dsimp [b]; omega
  have hc : cap d b L = P*P := cap_collapse hd hLb hP
  constructor
  · intro he
    by_cases h : L < 3*d+a
    · exact h
    · have hL : 3*d+a ≤ L := by omega
      have hz : modeW d b L 1 0 = 0 := by
        have hn : ¬ (d*3 + b ≤ L) := by omega
        simp [modeW, hopfQ, hn]
      have ht : modeW d a L 1 0 = 2 := by
        have hy : d*3 + a ≤ L := by omega
        simp [modeW, hopfQ, hy]
      have hm : modeW d b L 1 0 < modeW d a L 1 0 := by omega
      have hl : level d b L 1 < level d a L 1 := by
        unfold level
        exact sumBelow_strict_review (fun j => modeW_mono_review hab 1 j) 0 hm 2 (by omega)
      have hs : cap d b L < cap d a L := by
        unfold cap capK
        exact sumBelow_strict_review (fun k => level_mono_review hab k) 1 hl (L+1) (by omega)
      omega
  · intro h
    have he : cap d a L = cap d b L := by
      unfold cap capK
      apply sumBelow_congr
      intro k _
      unfold level
      apply sumBelow_congr
      intro j hj
      exact modeW_same_onset_review h hab (by omega)
    omega

end BergerCapacity
#print axioms BergerCapacity.cap_exact_onset_review
