module

public import DHK4.Cover.Edge
public import DHK4.Cover.Supply

@[expose] public section

namespace DHK4.Cover.Parts
open DenseHalfK4Free
variable {k : ℕ} (W : WeightedK4Free k)

noncomputable def lo (v : Fin k) : ℝ := if W.deg v < 1 / 2 then W.w v else 0
noncomputable def hi (v : Fin k) : ℝ := if W.deg v < 1 / 2 then 0 else W.w v

theorem split (v : Fin k) : lo W v + hi W v = W.w v := by
  unfold lo hi
  split <;> simp

theorem lo_nn (v : Fin k) : 0 ≤ lo W v := by
  unfold lo
  split
  · exact W.w_nonneg v
  · exact le_rfl

theorem hi_nn (v : Fin k) : 0 ≤ hi W v := by
  unfold hi
  split
  · exact le_rfl
  · exact W.w_nonneg v

theorem lo_sum : ∑ v, lo W v = W.lam := rfl

theorem hi_sum : ∑ v, hi W v = tVal W := by
  unfold tVal
  rw [eq_sub_iff_add_eq, ← lo_sum, ← Finset.sum_add_distrib]
  rw [← W.w_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [add_comm, split]

theorem lo_nb (v : Fin k) : nb W.G (lo W) v = degL W v := by
  unfold nb degL lo
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : W.G.Adj v u <;> simp [h]

theorem hi_nb (v : Fin k) : nb W.G (hi W) v = degH W v := by
  unfold nb degH hi
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : W.G.Adj v u
  · by_cases hu : W.deg u < 1 / 2
    · have hu0 : W.deg u < (2 : ℝ)⁻¹ := by
        convert hu using 1 ; norm_num
      simp [h, hu0]
    · have hu' : 1 / 2 ≤ W.deg u := le_of_not_gt hu
      have hu0 : ¬ W.deg u < (2 : ℝ)⁻¹ := by
        intro h0
        apply hu
        convert h0 using 1 ; norm_num
      have hu0' : (2 : ℝ)⁻¹ ≤ W.deg u := le_of_not_gt hu0
      simp [h, hu0]
  · simp [h]

theorem lo_edges : ee W.G (lo W) = W.uMass := by
  unfold WeightedK4Free.uMass
  rw [W.edgeMass_eq]
  congr 1
  funext v
  unfold lo
  split <;> ring

theorem hi_edges : ee W.G (hi W) = W.wMass := by
  unfold WeightedK4Free.wMass
  rw [W.edgeMass_eq]
  congr 1
  funext v
  unfold hi
  split <;> ring

theorem cross : ∑ v, lo W v * nb W.G (hi W) v = W.vMass := by
  unfold WeightedK4Free.vMass nb lo hi
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : W.G.Adj v u
  · by_cases hv : W.deg v < 1 / 2
    · by_cases hu : W.deg u < 1 / 2
      · have hv0 : W.deg v < (2 : ℝ)⁻¹ := by
          convert hv using 1 ; norm_num
        have hu0 : W.deg u < (2 : ℝ)⁻¹ := by
          convert hu using 1 ; norm_num
        simp [h, hv0, hu0]
      · have hu' : 1 / 2 ≤ W.deg u := le_of_not_gt hu
        have hv0 : W.deg v < (2 : ℝ)⁻¹ := by
          convert hv using 1 ; norm_num
        have hu0 : ¬ W.deg u < (2 : ℝ)⁻¹ := by
          intro h0
          apply hu
          convert h0 using 1 ; norm_num
        have hu0' : (2 : ℝ)⁻¹ ≤ W.deg u := le_of_not_gt hu0
        simp [h, hv0, hu0]
    · have hv' : 1 / 2 ≤ W.deg v := le_of_not_gt hv
      have hv0 : ¬ W.deg v < (2 : ℝ)⁻¹ := by
        intro h0
        apply hv
        convert h0 using 1 ; norm_num
      have hv0' : (2 : ℝ)⁻¹ ≤ W.deg v := le_of_not_gt hv0
      simp [h, hv0]
  · simp [h]

end DHK4.Cover.Parts
