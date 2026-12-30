module

public import DHK4.Profile.PhiNonpos

/-! # `z ≥ 0`, UPPER_PROOF section 2 -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free

theorem z_nonneg : ZNonnegSpec := by
  intro k W hF hl
  rcases lt_or_ge W.lam 1 with h1 | h1
  · have h := (DHK4.Profile.high_cost_lower W _ _ _ hF rfl rfl rfl (by linarith) h1).2.2.2 hl.le
    have ha : 0 < aVal W := sub_pos.mpr hl
    have h2 : 4 * W.lam * CVal W + 2 * QCoord W - 1 / 2 ≤ (W.wMass - (cExt : ℝ)) / aVal W := by
      rw [le_div_iff₀ ha]
      unfold QCoord CVal aVal
      linarith
    unfold WCoord; linarith
  · -- no high mass: the low half is cheap on both sides, `d < 1/2` everywhere
    exfalso
    have ht : ∑ v, Parts.hi W v = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun v _ => Parts.hi_nn W v)
      rw [Parts.hi_sum]; unfold tVal; linarith
    have hh : ∀ v, Parts.hi W v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => Parts.hi_nn W v).mp ht v (Finset.mem_univ v)
    have hZ : ZVal W = 0 := by
      rw [← DHK4.Shoulder.eps_add_G_eq_Z, ← DHK4.Profile.sum_excess]
      simp [hh]
    have hw : W.wMass = 0 := by
      rw [← Parts.hi_edges]; unfold ee; simp [hh]
    have he : eps W ≤ 0 := by
      have := DHK4.Shoulder.eps_add_G_eq_Z W
      have := DHK4.Shoulder.GVal_nonneg W
      linarith
    have hlam : W.lam = 1 := by
      have := Parts.hi_sum W
      unfold tVal at this; linarith
    have hv : W.vMass = 0 := by rw [← Parts.cross]; unfold nb; simp [hh]
    have hd := Parts.density_parts W
    have hb := DHK4.Profile.half_part W hF W.w_nonneg (fun v => le_rfl) W.w_sum (by norm_num)
    have hee := W.density_eq
    have hs : ∑ v, W.w v * W.deg v = W.density := rfl
    rw [hs] at hb
    unfold eps at he
    have hc : (cExt : ℝ) = 425 / 6498 := by norm_num [cExt]
    rcases lt_max_iff.mp hb with hb | hb <;> rw [hc] at hb <;> linarith

end DHK4.Cover
