module

public import DHK4.Cover.CovDefs
public import DHK4.Cover.RootDegree
public import DHK4.Cover.CoverPrice

/-! # What a cell says about a graph in it -/

@[expose] public section

namespace DHK4.Cover.Cov
open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts DHK4.Shoulder

theorem FQ_cast : ((FQ : ℚ) : ℝ) = FVal := by unfold FQ FVal; push_cast; ring

variable {k : ℕ}

/-- `W` lies in the cell. -/
structure In (W : WeightedK4Free k) (c : Cell) : Prop where
  l : (c.l : ℝ) ≤ W.lam
  h : W.lam ≤ (c.h : ℝ)
  e : (c.e : ℝ) ≤ eps W
  E : eps W ≤ (c.E : ℝ)
  v : (c.v : ℝ) ≤ QCoord W
  V : QCoord W ≤ (c.V : ℝ)
  w : (c.w : ℝ) ≤ WCoord W
  Wt : WCoord W ≤ (c.W : ℝ)
  g : (c.g : ℝ) ≤ GVal W

/-- The real numbers a cell provides. -/
structure Num (W : WeightedK4Free k) (c : Cell) : Prop where
  half : (1 : ℝ) / 2 < c.l
  one : (c.h : ℝ) < 1
  e2 : 2 * FVal < (c.e : ℝ)
  E2 : (c.E : ℝ) < 2 * (cExt : ℝ)
  W0 : (0 : ℝ) ≤ c.W
  g0 : (0 : ℝ) ≤ c.g
  cm : ((c.cm : ℚ) : ℝ) ≤ CVal W
  cm0 : (0 : ℝ) < (c.cm : ℚ)
  cp : CVal W ≤ ((c.cp : ℚ) : ℝ)
  w' : ((c.w' : ℚ) : ℝ) ≤ WCoord W
  wlo : ((c.wlo : ℚ) : ℝ) ≤ W.wMass
  U : W.uMass ≤ ((c.U : ℚ) : ℝ)
  ulo : ((c.ulo : ℚ) : ℝ) ≤ W.uMass
  D : DVal W ≤ ((c.D : ℚ) : ℝ)
  Glo : ((c.Glo : ℚ) : ℝ) ≤ GVal W
  Ghi : GVal W ≤ ((c.Ghi : ℚ) : ℝ)

theorem lin_min {a x y : ℝ} {z : ℝ} (h1 : x ≤ a) (h2 : a ≤ y) : min (x * z) (y * z) ≤ a * z := by
  rcases le_total 0 z with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 h)
theorem lin_max {a x y : ℝ} {z : ℝ} (h1 : x ≤ a) (h2 : a ≤ y) : a * z ≤ max (x * z) (y * z) := by
  rcases le_total 0 z with h | h
  · exact (mul_le_mul_of_nonneg_right h2 h).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right h1 h).trans (le_max_left _ _)

theorem num_of_in {W : WeightedK4Free k} {c : Cell} (hF : W.FailsStrict (cExt : ℝ)) (hc : c.ok = true) (I : In W c) :
    Num W c := by
  simp only [Cell.ok, decide_eq_true_eq] at hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  have h1 : (1 : ℝ) / 2 < c.l := by have := (Rat.cast_lt (K := ℝ)).mpr h1; push_cast at this; exact this
  have h2 : (c.h : ℝ) < 1 := by have := (Rat.cast_lt (K := ℝ)).mpr h2; push_cast at this; exact this
  have h3 : 2 * FVal < (c.e : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr h3; push_cast [FQ_cast] at this; exact this
  have h4 : (c.E : ℝ) < 2 * (cExt : ℝ) := by have := (Rat.cast_lt (K := ℝ)).mpr h4; push_cast at this; exact this
  have h5 : (0 : ℝ) ≤ c.W := by exact_mod_cast h5
  have h6 : (0 : ℝ) ≤ c.g := by exact_mod_cast h6
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le h1 I.l
  have ha : 0 < aVal W := sub_pos.mpr hl
  have ha0 : (c.l : ℝ) - 1 / 2 ≤ aVal W := by unfold aVal; linarith [I.l]
  have ha1 : aVal W ≤ (c.h : ℝ) - 1 / 2 := by unfold aVal; linarith [I.h]
  obtain ⟨hu, hd, -, -⟩ := coord W hl
  have hw := w_identity W hl
  have hcm : ((c.cm : ℚ) : ℝ) ≤ CVal W := by unfold Cell.cm CVal; push_cast; linarith [I.E]
  have hcm0 : (0 : ℝ) < (c.cm : ℚ) := by unfold Cell.cm; push_cast; linarith
  have hcp : CVal W ≤ ((c.cp : ℚ) : ℝ) := by unfold Cell.cp CVal; push_cast; linarith [I.e]
  have hw' : ((c.w' : ℚ) : ℝ) ≤ WCoord W := by
    unfold Cell.w'
    rw [Rat.cast_max]
    refine max_le I.w ?_
    have hz := z_nonneg W hF hl
    push_cast
    have := mul_le_mul I.l hcm hcm0.le (by linarith : 0 ≤ W.lam)
    linarith [I.v]
  have hG : QCoord W = CVal W - GVal W := rfl
  refine ⟨h1, h2, h3, h4, h5, h6, hcm, hcm0, hcp, hw', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Cell.wlo
    push_cast
    have h7 := lin_min (z := ((c.w' : ℚ) : ℝ) - 1 / 2) ha0 ha1
    have h8 := mul_le_mul_of_nonneg_left (sub_le_sub_right hw' (1 / 2)) ha.le
    linarith
  · unfold Cell.U
    push_cast
    have h7 := mul_le_mul_of_nonneg_left I.Wt ha.le
    have h8 := mul_le_mul_of_nonneg_right ha1 h5
    linarith [I.V]
  · unfold Cell.ulo
    push_cast
    have h7 := lin_min (z := ((c.w' : ℚ) : ℝ)) ha0 ha1
    have h8 := mul_le_mul_of_nonneg_left hw' ha.le
    linarith [I.v]
  · unfold Cell.D
    have h8 := mul_le_mul_of_nonneg_left I.Wt ha.le
    have hlam : W.lam = aVal W + 1 / 2 := by unfold aVal; ring
    push_cast
    split_ifs with hc
    · have hc : 4 * (c.h : ℝ) ≤ 4 * c.W + 1 := by exact_mod_cast hc
      have h9 : aVal W * (2 * (c.W : ℝ) - W.lam) ≤ ((c.h : ℝ) - 1 / 2) * (2 * c.W - c.h) := by
        have := mul_nonneg (sub_nonneg.mpr I.h) (by linarith [I.h] : 0 ≤ 2 * (c.W : ℝ) + 1 / 2 - c.h - W.lam)
        rw [hlam] at this ⊢; linarith
      push_cast; linarith [I.V]
    · have h9 := lin_max (z := 2 * (c.W : ℝ) - c.l) ha0 ha1
      have h10 := mul_le_mul_of_nonneg_left (by linarith [I.l] : 2 * (c.W : ℝ) - W.lam ≤ 2 * c.W - c.l) ha.le
      push_cast; linarith [I.V]
  · unfold Cell.Glo
    rw [Rat.cast_max]
    refine max_le I.g ?_
    push_cast; linarith [I.V]
  · unfold Cell.Ghi
    push_cast; linarith [I.v]

end DHK4.Cover.Cov
