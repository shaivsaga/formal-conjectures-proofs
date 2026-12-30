module

public import DHK4.Cover.WalkGraph

@[expose] public section

namespace DHK4.Cover.Walk

open DenseHalfK4Free
open scoped BigOperators

noncomputable def lowProfile {k : ℕ} (W : WeightedK4Free k) : Fin k → ℝ :=
  fun v => if W.deg v < 1 / 2 then W.w v else 0

noncomputable def highProfile {k : ℕ} (W : WeightedK4Free k) : Fin k → ℝ :=
  fun v => if W.deg v < 1 / 2 then 0 else W.w v

theorem lowProfile_nonneg {k : ℕ} (W : WeightedK4Free k) :
    ∀ v, 0 ≤ lowProfile W v := by
  intro v
  unfold lowProfile
  split_ifs
  · exact W.w_nonneg v
  · exact le_rfl

theorem highProfile_nonneg {k : ℕ} (W : WeightedK4Free k) :
    ∀ v, 0 ≤ highProfile W v := by
  intro v
  unfold highProfile
  split_ifs
  · exact le_rfl
  · exact W.w_nonneg v

theorem low_high_add {k : ℕ} (W : WeightedK4Free k) :
    ∀ v, lowProfile W v + highProfile W v = W.w v := by
  intro v
  unfold lowProfile highProfile
  split_ifs <;> simp

theorem lowProfile_mass {k : ℕ} (W : WeightedK4Free k) :
    ∑ v, lowProfile W v = W.lam := rfl

theorem highProfile_mass {k : ℕ} (W : WeightedK4Free k) :
    ∑ v, highProfile W v = 1 - W.lam := by
  have h := W.w_sum
  have hs : (∑ v, lowProfile W v) + ∑ v, highProfile W v = 1 := by
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun v _ => low_high_add W v).trans h
  rw [lowProfile_mass W] at hs
  linarith

theorem highProfile_support {k : ℕ} (W : WeightedK4Free k) :
    ∀ v, highProfile W v ≠ 0 → ¬ W.deg v < 1 / 2 := by
  intro v hv hlow
  unfold highProfile at hv
  rw [ite_eq_left hlow] at hv
  exact hv rfl

theorem lowProfile_support {k : ℕ} (W : WeightedK4Free k) :
    ∀ v, lowProfile W v ≠ 0 → W.deg v < 1 / 2 := by
  intro v hv
  by_contra hlow
  unfold lowProfile at hv
  rw [ite_eq_right hlow] at hv
  exact hv rfl

theorem miss_nonneg {k : ℕ} {W : WeightedK4Free k} {Z : Fin k → ℝ}
    (hZ : ∀ v, 0 ≤ Z v) (hZm : ∑ v, Z v = 1 - W.lam) :
    ∀ v, 0 ≤ (1 - W.lam) - nb W.G Z v := by
  intro v
  have hnb := nb_le_mass W.G hZ v
  linarith

theorem low_mass_gt_half {k : ℕ} {W : WeightedK4Free k} {B : Bounds}
    (hI : InBounds W B) : 1 / 2 < W.lam := by
  exact lt_of_lt_of_le hI.h_half hI.h_lo

theorem high_mass_pos {k : ℕ} {W : WeightedK4Free k} {B : Bounds}
    (hI : InBounds W B) : 0 < 1 - W.lam := by
  have := hI.h_hi
  have := hI.h_lt_one
  linarith

end DHK4.Cover.Walk
