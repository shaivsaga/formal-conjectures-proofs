module

public import DHK4.Cover.CoordParts

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free Parts
variable {k : ℕ} (W : WeightedK4Free k)

theorem Parts.density_parts : W.density = 2 * (W.uMass + W.wMass + W.vMass) := by
  have h := ee_add W.G (lo W) (hi W)
  simp only [Parts.split, lo_edges, hi_edges, cross] at h
  rw [W.density_eq, h]

theorem Parts.low_degree_sum : ∑ v, lo W v * W.deg v = 2 * W.uMass + W.vMass := by
  rw [← lo_edges, ← cross]
  unfold ee
  simp only [hdeg_split W, mul_add, Finset.sum_add_distrib, lo_nb, hi_nb]
  ring

theorem Parts.deficit : GVal W = W.lam / 2 - (2 * W.uMass + W.vMass) := by
  rw [← low_degree_sum, ← lo_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold lo
  split <;> ring

theorem Parts.high_missing : ∑ v, hi W v * missM W v = DVal W := by
  unfold missM DVal
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hi_sum]
  have h := pair_comm W.G (hi W) (lo W)
  rw [cross] at h
  simp only [lo_nb] at h
  rw [h, mul_comm]

theorem Parts.w_identity (hl : 1 / 2 < W.lam) :
    aVal W * WCoord W = aVal W / 2 + W.wMass - (cExt : ℝ) := by
  have ha : 0 < aVal W := sub_pos.mpr hl
  unfold WCoord
  rw [mul_add, mul_div_cancel₀ _ ha.ne']
  ring

theorem coord : CoordSpec := by
  intro k W hl
  have hw := w_identity W hl
  have hd := density_parts W
  have hg := deficit W
  refine ⟨?_, ?_, (lowMiss_eq_D W).symm, ?_⟩
  · unfold QCoord CVal eps
    unfold aVal at hw ⊢
    linarith only [hw, hd, hg]
  · unfold QCoord CVal eps DVal tVal
    unfold aVal at hw ⊢
    linarith only [hw, hd, hg]
  · rw [← high_missing]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : W.deg v < 1 / 2
    · have h0 : W.deg v < (2 : ℝ)⁻¹ := by
        convert h using 1 ; norm_num
      simp [hi, h0]
    · have h0 : ¬ W.deg v < (2 : ℝ)⁻¹ := by
        intro h1
        apply h
        convert h1 using 1 ; norm_num
      simp [hi, h0]

end DHK4.Cover
