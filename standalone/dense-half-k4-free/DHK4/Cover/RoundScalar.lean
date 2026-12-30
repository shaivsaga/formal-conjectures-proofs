module

public import DHK4.Cover.Bounds

/-! # Scalar estimates of the rounded test (18) -/

@[expose] public section

namespace DHK4.Cover.Round

/-- `Y₀` is increasing on `[0, B₀]`. -/
theorem full_side {b B0 R q u h κ h1 : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ B0) (hB : B0 ≤ 183 / 1000)
    (hR : 0 ≤ R) (hκ : 0 < κ) (hh : 0 < h) (hh1 : h ≤ h1) (hu : u / h ^ 2 ≤ R)
    (hq : q = κ / (4 * h1)) (hder : 0 < 1 / 2 - 4 * B0 / 3 - R - q) :
    b ^ 2 / 3 + ((1 / 2 - b) / h) ^ 2 * u + (1 / 2 - b) / h * (b * (h - κ / 2))
      ≤ B0 / 2 - 2 * B0 ^ 2 / 3 + (1 / 2 - B0) ^ 2 * R - (1 / 2 - B0) * B0 * κ / (2 * h1) := by
  have hh1' : 0 < h1 := lt_of_lt_of_le hh hh1
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have e1 : ((1 / 2 - b) / h) ^ 2 * u = (1 / 2 - b) ^ 2 * (u / h ^ 2) := by field_simp
  have e2 : (1 / 2 - b) / h * (b * (h - κ / 2)) = (1 / 2 - b) * b - 2 * ((1 / 2 - b) * b) * (κ / (4 * h)) := by
    field_simp; ring
  have e3 : (1 / 2 - B0) * B0 * κ / (2 * h1) = 2 * ((1 / 2 - B0) * B0) * q := by rw [hq]; field_simp; ring
  have h3 : q ≤ κ / (4 * h) := by
    rw [hq]; exact div_le_div_of_nonneg_left hκ.le (by linarith) (by linarith)
  have h4 : 0 ≤ (1 / 2 - b) * b := mul_nonneg (by linarith) hb0
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have h6 := mul_le_mul_of_nonneg_left hu (sq_nonneg (1 / 2 - b))
  rw [e1, e2, e3]
  have h7 : 0 ≤ (B0 - b) * ((1 / 2 - 4 * B0 / 3 - R - q) + 2 * (B0 - b) / 3 + (B0 + b) * R + 2 * (B0 + b) * q) := by
    refine mul_nonneg (by linarith) ?_
    have a1 := mul_nonneg (by linarith : 0 ≤ B0 + b) hR
    have a2 := mul_nonneg (by linarith : 0 ≤ B0 + b) hq0
    linarith
  linarith

/-- The expression `X₀` of (18). -/
noncomputable def X0 (A a0 R B0 D l b : ℝ) : ℝ :=
  (A + b) * (1 / 2 - (A + b)) + (A - a0) * max 0 (2 * (A + b) - 1 / 2) + (A + b) ^ 2 * R +
    (B0 - b) ^ 2 + max 0 (B0 - 2 * b - a0) * D / l

theorem max_conv {p q s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    max 0 ((1 - s) * p + s * q) ≤ (1 - s) * max 0 p + s * max 0 q := by
  have h1' : 0 ≤ 1 - s := by linarith
  refine max_le (add_nonneg (mul_nonneg h1' (le_max_left _ _)) (mul_nonneg h0 (le_max_left _ _))) ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) h1')
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)

/-- `X₀` is convex in `b`, so its two endpoint values suffice. -/
theorem X0_lt {A a0 R B0 D l b c : ℝ} (hA : a0 ≤ A) (hR : 0 ≤ R) (hD : 0 ≤ D) (hl : 0 < l)
    (hb0 : 0 ≤ b) (hb : b ≤ B0) (h0 : X0 A a0 R B0 D l 0 < c) (h1 : X0 A a0 R B0 D l B0 < c) :
    X0 A a0 R B0 D l b < c := by
  rcases (hb0.trans hb).eq_or_lt with hB | hB
  · have : b = 0 := by linarith
    rw [this]; exact h0
  obtain ⟨s, hs⟩ : ∃ s, s = b / B0 := ⟨_, rfl⟩
  have hbs : b = s * B0 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs]; exact (div_le_one hB).mpr hb
  have hkey : X0 A a0 R B0 D l b ≤ (1 - s) * X0 A a0 R B0 D l 0 + s * X0 A a0 R B0 D l B0 := by
    have m1 := max_conv (p := 2 * (A + 0) - 1 / 2) (q := 2 * (A + B0) - 1 / 2) hs0 hs1
    have m2 := max_conv (p := B0 - 2 * 0 - a0) (q := B0 - 2 * B0 - a0) hs0 hs1
    have e1 : (1 - s) * (2 * (A + 0) - 1 / 2) + s * (2 * (A + B0) - 1 / 2) = 2 * (A + b) - 1 / 2 := by
      rw [hbs]; ring
    have e2 : (1 - s) * (B0 - 2 * 0 - a0) + s * (B0 - 2 * B0 - a0) = B0 - 2 * b - a0 := by
      rw [hbs]; ring
    rw [e1] at m1; rw [e2] at m2
    have n1 := mul_le_mul_of_nonneg_left m1 (sub_nonneg.mpr hA)
    have n2 := mul_le_mul_of_nonneg_right m2 (div_nonneg hD hl.le)
    have n3 : 0 ≤ s * (1 - s) * B0 ^ 2 * R :=
      mul_nonneg (mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)) hR
    have e3 : (1 - s) * ((A + 0) * (1 / 2 - (A + 0)) + (A + 0) ^ 2 * R + (B0 - 0) ^ 2)
        + s * ((A + B0) * (1 / 2 - (A + B0)) + (A + B0) ^ 2 * R + (B0 - B0) ^ 2)
        - ((A + b) * (1 / 2 - (A + b)) + (A + b) ^ 2 * R + (B0 - b) ^ 2) = s * (1 - s) * B0 ^ 2 * R := by
      rw [hbs]; ring
    unfold X0
    simp only [mul_div_assoc]
    linarith
  refine hkey.trans_lt ?_
  rcases hs0.eq_or_lt with h | h
  · rw [← h]; linarith
  · have a1 := mul_lt_mul_of_pos_left h1 h
    have a2 := mul_le_mul_of_nonneg_left h0.le (by linarith : 0 ≤ 1 - s)
    linarith

/-- The other side of the rounding is bounded by `X₀ b`. -/
theorem rest_side {A a0 a b B0 z N N' D l h R u : ℝ} (ha0 : 0 ≤ a) (ha : a0 ≤ a) (haA : a ≤ A)
    (hb0 : 0 ≤ b) (hz0 : 0 ≤ z) (hz : b + z / 2 ≤ B0) (hN0 : 0 ≤ N) (hNN : N ≤ N') (hND : N ≤ D)
    (hl : 0 < l) (hlh : l ≤ h) (hR : 0 ≤ R) (hu : u / h ^ 2 ≤ R) :
    (z ^ 2 / 4 + z / 2 * N / h) + ((a + b) / h) ^ 2 * u + (a + b) / h * (h * (1 / 2 - a - b) - N')
      ≤ X0 A a0 R B0 D l b := by
  have hh : 0 < h := lt_of_lt_of_le hl hlh
  have e1 : ((a + b) / h) ^ 2 * u = (a + b) ^ 2 * (u / h ^ 2) := by field_simp
  have e2 : (a + b) / h * (h * (1 / 2 - a - b) - N') = (a + b) * (1 / 2 - a - b) - (a + b) * (N' / h) := by
    field_simp
  have hNh : N / h ≤ N' / h := div_le_div_of_nonneg_right hNN hh.le
  have hNh0 : 0 ≤ N / h := div_nonneg hN0 hh.le
  have hNl : N / h ≤ D / l := div_le_div₀ (hN0.trans hND) hND hl hlh
  have t1 : (a + b) * (N / h) ≤ (a + b) * (N' / h) := mul_le_mul_of_nonneg_left hNh (by linarith)
  have t2 : (a + b) ^ 2 * (u / h ^ 2) ≤ (A + b) ^ 2 * R :=
    (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hR)
  have t3 : (z / 2) ^ 2 ≤ (B0 - b) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have t4 : (z / 2 - (a + b)) * (N / h) ≤ max 0 (B0 - 2 * b - a0) * (D / l) :=
    (mul_le_mul_of_nonneg_right ((by linarith : z / 2 - (a + b) ≤ B0 - 2 * b - a0).trans (le_max_right _ _))
      hNh0).trans (mul_le_mul_of_nonneg_left hNl (le_max_left _ _))
  have t5 : (a + b) * (1 / 2 - a - b) ≤
      (A + b) * (1 / 2 - (A + b)) + (A - a0) * max 0 (2 * (A + b) - 1 / 2) := by
    have m0 : 0 ≤ max 0 (2 * (A + b) - 1 / 2) := le_max_left _ _
    have m1 := mul_le_mul_of_nonneg_left (le_max_right 0 (2 * (A + b) - 1 / 2)) (sub_nonneg.mpr haA)
    have m2 := mul_nonneg (sub_nonneg.mpr ha) m0
    have m3 := sq_nonneg (A - a)
    nlinarith
  rw [e1, e2]
  unfold X0
  rw [mul_div_assoc, mul_div_assoc]
  linarith

end DHK4.Cover.Round
