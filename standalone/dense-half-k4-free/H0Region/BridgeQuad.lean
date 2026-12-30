module

public import H0Region.Vec

/-! # The bridge quadratic: all missing hub mass is credited, not only the part over the two neighbourhoods -/

@[expose] public section

namespace DenseHalfK4Free
namespace H0R

/-- The set of admissible bridge penalties `Π`. -/
structure BR (h D E E2 Pi : ℝ) : Prop where
  K : 0 < h ^ 2 - E
  c2 : 0 < 4 * (h ^ 2 - E) * (850 / 3249 - Pi) - (h - D) ^ 2
  c0 : (4 * (h ^ 2 - E) * E2 + D * (h - D)) ^ 2
    ≤ 4 * ((h ^ 2 - E) * (Pi - 2 * E2) - D ^ 2 / 4) * (4 * (h ^ 2 - E) * (850 / 3249 - Pi) - (h - D) ^ 2)

theorem pos_of_mul {a b : ℝ} (ha : 0 < a) (h : 0 ≤ a * b) : 0 ≤ b := nonneg_of_mul_nonneg_right h ha

theorem quad_nonneg {c2 c0 b L X : ℝ} (hc2 : 0 < c2) (hb : b ^ 2 ≤ L ^ 2) (h : L ^ 2 ≤ 4 * c0 * c2) :
    0 ≤ c2 * X ^ 2 - b * X + c0 := by
  refine pos_of_mul (a := 4 * c2) (by linarith) ?_
  have e : 4 * c2 * (c2 * X ^ 2 - b * X + c0) = (2 * c2 * X - b) ^ 2 + (4 * c0 * c2 - b ^ 2) := by ring
  rw [e]; have := sq_nonneg (2 * c2 * X - b); linarith

theorem sq_le_add {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s = 1 ∨ s = -1) : (b + s * a) ^ 2 ≤ (a + b) ^ 2 := by
  have h := mul_nonneg ha hb
  rcases hs with rfl | rfl
  · exact le_of_eq (by ring)
  · have e : (a + b) ^ 2 - (b + -1 * a) ^ 2 = 4 * (a * b) := by ring
    linarith

/-- Quadratic part of the bridge, half `T ≥ 0`. `s = 1` or `-1` is the side that carries the deleted edges. -/
theorem br_half {h D E E2 Pi X T s : ℝ} (hb : BR h D E E2 Pi) (hD : 0 ≤ D) (hDh : D ≤ h) (hE2 : 0 ≤ E2)
    (hs : s = 1 ∨ s = -1) :
    E2 * (1 / 2 + s * X) ≤ (h * T - X / 2) ^ 2 + (850 / 3249 - 1 / 4) * X ^ 2 - E * T ^ 2 - T * ((1 / 2 - X) * D)
      + Pi * (1 / 4 - X ^ 2) := by
  obtain ⟨hK, hc2, hc0⟩ := hb
  have hb2 := sq_le_add (a := 4 * (h ^ 2 - E) * E2) (b := D * (h - D)) (mul_nonneg (by linarith) hE2)
    (mul_nonneg hD (by linarith)) hs
  have hrem := quad_nonneg (X := X) hc2 hb2 hc0
  rw [← sub_nonneg]
  refine pos_of_mul (a := 4 * (h ^ 2 - E)) (by linarith) ?_
  have hid : 4 * (h ^ 2 - E) * ((h * T - X / 2) ^ 2 + (850 / 3249 - 1 / 4) * X ^ 2 - E * T ^ 2
      - T * ((1 / 2 - X) * D) + Pi * (1 / 4 - X ^ 2) - E2 * (1 / 2 + s * X))
      = (2 * (h ^ 2 - E) * T - (h * X + (1 / 2 - X) * D)) ^ 2
        + ((4 * (h ^ 2 - E) * (850 / 3249 - Pi) - (h - D) ^ 2) * X ^ 2
          - (D * (h - D) + s * (4 * (h ^ 2 - E) * E2)) * X + ((h ^ 2 - E) * (Pi - 2 * E2) - D ^ 2 / 4)) := by
    ring
  rw [hid]
  exact add_nonneg (sq_nonneg _) hrem

/-- The bridge quadratic beats the deleted edges at every point of the path. -/
theorem br_all {h D E E2 Pi x T DA DB d1 d2 : ℝ} (hb : BR h D E E2 Pi) (hDh : D ≤ h)
    (hA : 0 ≤ DA) (hB : 0 ≤ DB) (hAB : DA + DB ≤ D) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd : d1 + d2 ≤ E2)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (1 - x) * d1 + x * d2 ≤ (h * T - (x - 1 / 2) / 2) ^ 2 + (850 / 3249 - 1 / 4) * (x - 1 / 2) ^ 2 - E * T ^ 2
      + T * (x * DB - (1 - x) * DA) + Pi * (x * (1 - x)) := by
  have hD : 0 ≤ D := by linarith
  have hE2 : 0 ≤ E2 := by linarith
  have hmax : (1 - x) * d1 + x * d2 ≤ E2 * (1 / 2 + 1 * (x - 1 / 2)) ∨
      (1 - x) * d1 + x * d2 ≤ E2 * (1 / 2 + (-1) * (x - 1 / 2)) := by
    rcases le_total x (1 / 2) with hx | hx
    · right; nlinarith [mul_nonneg hd2 (by linarith : (0:ℝ) ≤ 1 - 2 * x), mul_nonneg (sub_nonneg.mpr hd) (by linarith : (0:ℝ) ≤ 1 - x)]
    · left; nlinarith [mul_nonneg hd1 (by linarith : (0:ℝ) ≤ 2 * x - 1), mul_nonneg (sub_nonneg.mpr hd) h0]
  rcases le_total 0 T with hT | hT
  · have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → E2 * (1 / 2 + σ * (x - 1 / 2)) ≤ _ := fun σ hσ =>
      br_half (X := x - 1 / 2) (T := T) hb hD hDh hE2 hσ
    have hlin : -(T * ((1 / 2 - (x - 1 / 2)) * D)) ≤ T * (x * DB - (1 - x) * DA) := by
      have : 0 ≤ T * (x * DB + (1 - x) * (D - DA)) :=
        mul_nonneg hT (add_nonneg (mul_nonneg h0 hB) (mul_nonneg (by linarith) (by linarith)))
      linarith
    rcases hmax with hm | hm
    · have := key 1 (Or.inl rfl); linarith
    · have := key (-1) (Or.inr rfl); linarith
  · have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → E2 * (1 / 2 + σ * (1 / 2 - x)) ≤ _ := fun σ hσ =>
      br_half (X := 1 / 2 - x) (T := -T) hb hD hDh hE2 hσ
    have hlin : -(-T * ((1 / 2 - (1 / 2 - x)) * D)) ≤ T * (x * DB - (1 - x) * DA) := by
      have : 0 ≤ -T * (x * (D - DB) + (1 - x) * DA) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg h0 (by linarith)) (mul_nonneg (by linarith) hA))
      linarith
    rcases hmax with hm | hm
    · have := key (-1) (Or.inr rfl); linarith
    · have := key 1 (Or.inl rfl); linarith

end H0R
end DenseHalfK4Free
