module

public import DHK4.Shoulder.JointSign
public import DHK4.Profile.HighCostLower

/-! # The sum test, UPPER_PROOF section 3 -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free DHK4.Cover.Parts DHK4.Shoulder
open scoped BigOperators

theorem sum_test : SumTestSpec := by
  intro k W B hI hs
  have hw : 0 ≤ W.wMass := by rw [← hi_edges]; exact ee_nonneg W.G (hi_nn W)
  have h1 := edge_extra W (aVal W + B.s) hI.tau_lo
  have hhigh : ∀ v, Sign.high W v = hi W v := fun v => by
    by_cases hv : W.deg v < 1 / 2
    · rw [Sign.high_zero W v hv]; unfold hi; rw [ite_eq_left hv]
    · rw [Sign.high_eq_weight W v hv]; unfold hi; rw [ite_eq_right hv]
  simp only [hhigh] at h1
  have hD : ∑ v, hi W v * missM W v = DVal W := high_missing W
  have hX : 0 ≤ B.X := by
    have ht : 0 < ∑ v, hi W v := by
      rw [hi_sum]; unfold tVal; linarith [hI.h_hi, hI.h_lt_one]
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht.ne'
    have hh : ¬ W.deg v < 1 / 2 := fun h => hv (by unfold hi; exact ite_eq_left h)
    refine le_trans ?_ (hI.x_hi v hh)
    rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
  have h2 : ∑ v, hi W v * (degH W v * missM W v) ≤ B.X * DVal W := by
    rw [← hD, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases h : W.deg v < 1 / 2
    · have : hi W v = 0 := by unfold hi; exact ite_eq_left h
      simp [this]
    · have := mul_le_mul_of_nonneg_right (hI.x_hi v h)
        (mul_nonneg (hi_nn W v) (DHK4.Profile.missM_nn W v))
      linarith
  have h3 : (B.l - 1 / 2 + B.s) * W.wMass ≤ (aVal W + B.s) * W.wMass :=
    mul_le_mul_of_nonneg_right (by unfold aVal; linarith [hI.h_lo]) hw
  have h4 := mul_le_mul_of_nonneg_left hI.D_hi hX
  linarith

end DHK4.Cover
