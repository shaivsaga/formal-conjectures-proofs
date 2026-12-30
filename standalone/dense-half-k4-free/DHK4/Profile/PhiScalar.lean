module

public import DHK4.Profile.TBounds

/-! # The matching upper bounds (8) at one high vertex, PROFILE section 4 -/

@[expose] public section

namespace DHK4.Profile
open DHK4.Cover

theorem F_pos : 0 < FVal := DHK4.Cover.Scaled.F_pos

/-- (8) for `x ≤ r`: the endpoint chord in `θ`. -/
theorem match_left {T K G A B V r b x a θ h : ℝ} (hG : 0 ≤ G) (hV : 0 ≤ V) (hr2 : r < 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hxr : x ≤ r) (hf : 0 ≤ x + a)
    (hh : h = 1 / 2 + a)
    (hq : r - x ≤ (A - B * x) * (1 / 2 - x))
    (hT : T ≤ K + G * (r - x) / (1 / 2 - x + θ * (x + a))) :
    (1 - b * θ) * T ≤ (1 - θ) * (K + G * (A - B * x) + V) + (1 - b) * θ * (K + G * (r - x) / h) := by
  have hd : 0 < 1 / 2 - x := by linarith
  obtain ⟨f, hfd⟩ : ∃ f, f = x + a := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = 1 / 2 - x := ⟨_, rfl⟩
  have hhd : h = d + f := by rw [hh, hdd, hfd]; ring
  rw [← hfd, ← hdd] at hT
  rw [← hfd] at hf
  rw [← hdd] at hd hq
  have hB : 0 < d + θ * f := by linarith [mul_nonneg hθ0 hf]
  have hbθ : 0 ≤ 1 - b * θ := by linarith [(mul_le_of_le_one_left hθ0 hb1).trans hθ1]
  have hchord : (1 - b * θ) / (d + θ * f) ≤ (1 - θ) / d + (1 - b) * θ / h := by
    have hh0 : 0 < d + f := by linarith
    rw [hhd]
    have e : (1 - θ) / d + (1 - b) * θ / (d + f) - (1 - b * θ) / (d + θ * f)
        = θ * (1 - θ) * (f * (f + b * d)) / (d * (d + f) * (d + θ * f)) := by
      field_simp; ring
    have : 0 ≤ θ * (1 - θ) * (f * (f + b * d)) / (d * (d + f) * (d + θ * f)) := by
      have h1 : 0 ≤ 1 - θ := by linarith
      positivity
    linarith
  have hg : 0 ≤ G * (r - x) := mul_nonneg hG (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hT hbθ
  have h2 := mul_le_mul_of_nonneg_left hchord hg
  have h3 : G * ((r - x) / d) ≤ G * (A - B * x) :=
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mpr hq) hG
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - θ)
  have h5 : 0 ≤ (1 - θ) * V := mul_nonneg (by linarith) hV
  have e1 : (1 - b * θ) * (K + G * (r - x) / (d + θ * f))
      = (1 - b * θ) * K + G * (r - x) * ((1 - b * θ) / (d + θ * f)) := by ring
  have e2 : G * (r - x) * ((1 - θ) / d + (1 - b) * θ / h)
      = (1 - θ) * (G * ((r - x) / d)) + (1 - b) * θ * (G * (r - x) / h) := by ring
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- The bound `T₊` past `r`. -/
noncomputable def Tp (e x : ℝ) : ℝ := if x ≤ 1 / 2 then KK e x else 2 * x * KK e (1 / 2)

/-- The largest slope of `T₊` past `r`. -/
noncomputable def Sl (E X r : ℝ) : ℝ :=
  if X ≤ 1 / 2 then 2 * FVal * (1 - r) else max (2 * FVal * (1 - r)) (2 * KK E (1 / 2))

theorem KK_half_pos {e : ℝ} (he : 2 * FVal < e) : 0 < KK e (1 / 2) := by
  have := F_pos
  unfold KK; linarith

theorem KK_mono {e x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) : KK e x ≤ KK e y := by
  have h : (1 - y) ^ 2 ≤ (1 - x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have := mul_le_mul_of_nonneg_left h F_pos.le
  unfold KK; linarith

theorem Tp_mono {e x y : ℝ} (he : 2 * FVal < e) (hxy : x ≤ y) : Tp e x ≤ Tp e y := by
  have hK := KK_half_pos he
  unfold Tp
  split_ifs with h1 h2 h2
  · exact KK_mono hxy (by linarith)
  · have h3 := KK_mono (e := e) h1 (by norm_num)
    push Not at h2
    have := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 2 * y) hK.le
    linarith
  · exact absurd (hxy.trans h2) h1
  · exact mul_le_mul_of_nonneg_right (by linarith) hK.le

/-- `T₊(X) - K(r)` grows with `ε`. -/
theorem Tp_eps {e E X r : ℝ} (hE : e ≤ E) : Tp e X - KK e r ≤ Tp E X - KK E r := by
  unfold Tp
  split_ifs with h
  · unfold KK; linarith
  · push Not at h
    have := mul_nonneg (by linarith : 0 ≤ X - 1 / 2) (sub_nonneg.mpr hE)
    unfold KK; linarith

theorem KK_slope {e x y : ℝ} : KK e y - KK e x ≤ 2 * FVal * (1 - x) * (y - x) := by
  have := mul_nonneg F_pos.le (sq_nonneg (y - x))
  unfold KK; linarith

theorem Tp_slope {e E X r x : ℝ} (hE : e ≤ E) (hr2 : r < 1 / 2) (hxr : r ≤ x) (hxX : x ≤ X) :
    Tp e x - KK e r ≤ Sl E X r * (x - r) := by
  have h0 : 2 * FVal * (1 - r) ≤ Sl E X r := by
    unfold Sl; split_ifs; exacts [le_rfl, le_max_left _ _]
  unfold Tp
  split_ifs with h
  · exact KK_slope.trans (mul_le_mul_of_nonneg_right h0 (by linarith))
  · push Not at h
    have h1 := (KK_slope (e := e) (x := r) (y := 1 / 2)).trans (mul_le_mul_of_nonneg_right h0 (by linarith))
    have h2 : 2 * KK e (1 / 2) ≤ Sl E X r := by
      unfold Sl; rw [ite_eq_right (by linarith)]
      exact le_trans (by unfold KK; linarith) (le_max_right _ _)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ x - 1 / 2)
    linarith

/-- (8) for `x ≥ r`, with the extra square. -/
theorem match_right {T e E G g G1 A B V r b s X x j θ h l : ℝ} (he : 2 * FVal < e) (hE : e ≤ E)
    (hg0 : 0 ≤ g) (hg : g ≤ G) (hG1 : G ≤ G1) (hB : 0 ≤ B) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hxr : r ≤ x) (hxX : x ≤ X)
    (hl : 0 < l) (hlh : l ≤ h) (hjx : j ≤ x) (hT : T ≤ Tp e x)
    (himp : Tp E X - KK E r ≤ V + min (g * (A - B * X)) (G1 * (A - B * X)))
    (hsq : b = 1 ∨ (s ≤ (1 - b / 2) * r ∧
      ∀ y, r ≤ y → y ≤ X → (1 - b) * (Sl E X r + G1 / l) * (y - r) ≤ ((1 - b / 2) * y - s) ^ 2)) :
    (1 - b * θ) * T ≤ (1 - θ) * (KK e r + G * (A - B * x) + V)
      + (1 - b) * θ * (KK e r + G * (r - x) / h) + θ * (x - s - b * j / 2) ^ 2 := by
  have hG0 : 0 ≤ G := hg0.trans hg
  have hh : 0 < h := lt_of_lt_of_le hl hlh
  have h0 : T ≤ KK e r + G * (A - B * x) + V := by
    have h1 := Tp_mono he hxX
    have h2 := Tp_eps (X := X) (r := r) hE
    have h3 : min (g * (A - B * X)) (G1 * (A - B * X)) ≤ G * (A - B * X) := by
      rcases le_total 0 (A - B * X) with h | h
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hg h)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hG1 h)
    have h4 := mul_nonneg hG0 (mul_nonneg hB (by linarith : 0 ≤ X - x))
    linarith
  have h5 : (1 - b) * (T - (KK e r + G * (r - x) / h)) ≤ (x - s - b * j / 2) ^ 2 := by
    rcases hsq with h | ⟨hs, hsq⟩
    · rw [h, sub_self, zero_mul]; exact sq_nonneg _
    · have h6 := Tp_slope (e := e) hE hr2 hxr hxX
      have h7 : G / h ≤ G1 / l := div_le_div₀ (hG0.trans hG1) hG1 hl hlh
      have h8 := mul_le_mul_of_nonneg_right h7 (by linarith : 0 ≤ x - r)
      have h9 : T - (KK e r + G * (r - x) / h) ≤ (Sl E X r + G1 / l) * (x - r) := by
        have : G * (r - x) / h = -(G / h * (x - r)) := by ring
        rw [this]; linarith
      have h10 := mul_le_mul_of_nonneg_left h9 (by linarith : 0 ≤ 1 - b)
      have h11 := hsq x hxr hxX
      have h12 : 0 ≤ (1 - b / 2) * x - s := by
        have := mul_le_mul_of_nonneg_left hxr (by linarith : 0 ≤ 1 - b / 2)
        linarith
      have h13 : (1 - b / 2) * x - s ≤ x - s - b * j / 2 := by
        have := mul_le_mul_of_nonneg_left hjx hb0
        linarith
      have h14 := pow_le_pow_left₀ h12 h13 2
      linarith
  have a1 := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - θ)
  have a2 := mul_le_mul_of_nonneg_left h5 hθ0
  linarith

end DHK4.Profile
