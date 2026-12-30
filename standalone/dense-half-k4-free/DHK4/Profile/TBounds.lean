module

public import DHK4.Shoulder.RootCap

/-! # PROFILE (3): the three bounds for the high-neighbour excess -/

@[expose] public section

namespace DHK4.Profile
open DenseHalfK4Free DHK4.Cover DHK4.Shoulder
open scoped BigOperators

/-- `K(q) = ε/2 - F(1-q)²`. -/
noncomputable def KK (e q : ℝ) : ℝ := e / 2 - FVal * (1 - q) ^ 2

variable {k : ℕ} {W : WeightedK4Free k} {v : Fin k} {r : ℝ}

theorem T_left (hF : W.FailsStrict (cExt : ℝ)) (hv : ¬ W.deg v < 1 / 2) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hgap : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2) (hx : degH W v ≤ r) :
    highT W v ≤ KK (eps W) r + GVal W * (r - degH W v) / degL W v := by
  have hd := degH_add_degL W v
  have hv' := not_lt.mp hv
  have hB : 0 < degL W v := by linarith
  have hf : (r - degH W v) / degL W v * degL W v = r - degH W v := div_mul_cancel₀ _ hB.ne'
  have h := highT_le W v r ((r - degH W v) / degL W v) hF hv' hr hr2 hgap
    (div_nonneg (by linarith) hB.le) ((div_le_one hB).mpr (by linarith))
    (by rw [hf]; linarith) (by rw [hf]; linarith)
  rw [hf, show degH W v + (r - degH W v) = r by ring] at h
  unfold KK
  have e : (r - degH W v) / degL W v * GVal W = GVal W * (r - degH W v) / degL W v := by ring
  rw [e] at h; exact h

theorem T_mid (hF : W.FailsStrict (cExt : ℝ)) (hv : ¬ W.deg v < 1 / 2) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hgap : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2) (hx : r ≤ degH W v)
    (hx2 : degH W v ≤ 1 / 2) : highT W v ≤ KK (eps W) (degH W v) := by
  have h := highT_le W v r 0 hF (not_lt.mp hv) hr hr2 hgap le_rfl zero_le_one
    (by linarith) (by linarith)
  unfold KK
  simpa only [zero_mul, add_zero] using h

theorem T_right (hF : W.FailsStrict (cExt : ℝ)) (hv : ¬ W.deg v < 1 / 2) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hgap : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2) (hx : 1 / 2 ≤ degH W v) :
    highT W v ≤ 2 * degH W v * KK (eps W) (1 / 2) := by
  set x := degH W v with hxdef
  have hx0 : 0 < 2 * x := by linarith
  have hq1 : 1 / (2 * x) ≤ 1 := by rw [div_le_one hx0]; linarith
  have hq0 : 0 ≤ 1 / (2 * x) := by positivity
  let P : Fin k → ℝ := fun u => 1 / (2 * x) * (if W.G.Adj v u ∧ ¬ (W.deg u < 1 / 2) then W.w u else 0)
  have hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u := fun u => by
    simp only [P]
    split_ifs
    · exact ⟨mul_nonneg hq0 (W.w_nonneg u), mul_le_of_le_one_left (W.w_nonneg u) hq1⟩
    · rw [mul_zero]; exact ⟨le_rfl, W.w_nonneg u⟩
  have hN : ∀ u, ¬ W.G.Adj v u → P u = 0 := fun u hu => by
    simp only [P]; rw [ite_eq_right (fun h => hu h.1), mul_zero]
  have hm : ∑ u, P u = 1 / 2 := by
    have : ∑ u, P u = 1 / (2 * x) * x := by simp only [P]; rw [← Finset.mul_sum]; rfl
    rw [this]; field_simp
  have h := scaled_half_first W v r P hF (not_lt.mp hv) hr hr2 hgap hP hN (by rw [hm]; exact hr2.le) hm.le
  have hman := mantel W.G (fun u => (hP u).1)
    (W.triFree_nbhd v fun u hu => by by_contra ha; exact hu (hN u ha))
  have hT : ∑ u, P u * (W.deg u - 1 / 2) = 1 / (2 * x) * highT W v := by
    unfold highT; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [P]; split_ifs <;> ring
  rw [hT, hm] at h
  rw [hm] at hman
  have h2 : 1 / (2 * x) * highT W v ≤ KK (eps W) (1 / 2) := by unfold KK; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hx0.le
  have e : 2 * x * (1 / (2 * x) * highT W v) = highT W v := by field_simp
  rw [e] at h3; exact h3

end DHK4.Profile
