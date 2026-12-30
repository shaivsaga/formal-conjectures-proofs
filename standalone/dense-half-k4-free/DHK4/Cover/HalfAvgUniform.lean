module

public import DHK4.Cover.HalfAvg
public import DHK4.Shoulder.CoverFloor

/-! # Averaging with a uniform low part, and the low-edge bound on `δ`, UPPER_PROOF sections 1 and 3 -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free DHK4.Cover.Parts DHK4.Shoulder
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- The uniform low part, in terms of `lo`. -/
theorem uniform_half (x : Fin k → ℝ) (j : ℝ) (hx : ∀ v, 0 ≤ x v ∧ x v ≤ W.w v)
    (hl : ∀ v, W.deg v < 1 / 2 → x v = 0) (hj : ∑ v, x v = j) (hj3 : j ≤ 1 / 3) (hlam : 1 / 2 - j ≤ W.lam) :
    ee W.G (fun v => x v + (1 / 2 - j) / W.lam * lo W v) ≤
      j / 2 - 3 * j ^ 2 / 4 + ((1 / 2 - j) / W.lam) ^ 2 * W.uMass := by
  have hl0 : 0 < W.lam := by linarith
  have hr0 : 0 ≤ (1 / 2 - j) / W.lam := div_nonneg (by linarith) hl0.le
  have hr1 : (1 / 2 - j) / W.lam ≤ 1 := (div_le_one hl0).mpr hlam
  have h := high_half_avg_gen W x (fun v => (1 / 2 - j) / W.lam * lo W v) j hx hl
    (fun v => ⟨mul_nonneg hr0 (lo_nn W v), (mul_le_of_le_one_left (lo_nn W v) hr1).trans
      (by linarith [split W v, hi_nn W v])⟩)
    (fun v hv => by unfold lo; rw [ite_eq_right hv, mul_zero]) hj
    (by rw [← Finset.mul_sum, lo_sum]; exact div_mul_cancel₀ _ hl0.ne') hj3
  rwa [ee_smul, lo_edges] at h

theorem high_half_avg : HighHalfAvgSpec := by
  intro k W x j hx hl hj _ hj3 hlam
  have h := uniform_half W x j hx hl hj hj3 hlam
  have e : (fun v => x v + (if W.deg v < 1 / 2 then ((1 / 2 - j) / W.lam) * W.w v else 0))
      = fun v => x v + (1 / 2 - j) / W.lam * lo W v := by
    funext v; unfold lo; split_ifs <;> simp
  rw [e]; exact h

theorem low_edge_delta : LowEdgeDeltaSpec := by
  intro k W B r hF hI R hr hr3 hR hc1 hc2 u v huv hu hv
  have eR : R = B.U / B.l ^ 2 := rfl
  clear_value R
  by_contra hcon
  push Not at hcon
  have hl := hI.h_lo; have hh1 := hI.h_hi; have hlh := hI.h_half; have h1 := hI.h_lt_one
  have hlam : 0 < W.lam := by linarith
  have hu0 : 0 ≤ W.uMass := by rw [← lo_edges]; exact ee_nonneg W.G (lo_nn W)
  have hU : 0 ≤ B.U := hu0.trans hI.u_hi
  have hR0 : 0 ≤ R := by rw [eR]; positivity
  have huR : W.uMass / W.lam ^ 2 ≤ R := by
    rw [eR]
    exact div_le_div₀ hU hI.u_hi (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hl 2)
  -- the common high neighbours, and the rest
  let I : Fin k → ℝ := fun z => if W.G.Adj u z ∧ W.G.Adj v z then hi W z else 0
  let P : Fin k → ℝ := fun z => hi W z - I z
  have I0 : ∀ z, 0 ≤ I z := fun z => by simp only [I]; split_ifs; exacts [hi_nn W z, le_rfl]
  have IH : ∀ z, I z ≤ hi W z := fun z => by simp only [I]; split_ifs; exacts [le_rfl, hi_nn W z]
  have P0 : ∀ z, 0 ≤ P z := fun z => sub_nonneg.mpr (IH z)
  have Ie : ee W.G I = 0 := by
    unfold ee
    have : ∀ z, I z * nb W.G I z = 0 := fun z => by
      by_cases hz : I z = 0
      · rw [hz, zero_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun y _ => ?_)
      split_ifs with ha
      · by_contra hy
        have g : ∀ t, I t ≠ 0 → W.G.Adj u t ∧ W.G.Adj v t := fun t ht => by
          by_contra hn; exact ht (ite_eq_right hn)
        exact W.no_k4 huv (g z hz).1 (g y hy).1 (g z hz).2 (g y hy).2 ha
      · rfl
    simp [this]
  obtain ⟨j, hj⟩ : ∃ j, j = ∑ z, P z := ⟨_, rfl⟩
  have hj0 : 0 ≤ j := hj ▸ Finset.sum_nonneg fun z _ => P0 z
  have hjr : j < r := by
    refine lt_of_le_of_lt ?_ hcon
    unfold missDelta
    rw [← hi_nb, ← hi_nb, ← hi_sum, hj]
    unfold nb
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have := hi_nn W z
    simp only [P, I]
    by_cases a1 : W.G.Adj u z <;> by_cases a2 : W.G.Adj v z <;> simp [a1, a2, this]
  have hIm : ∑ z, I z = 1 - W.lam - j := by
    have : ∑ z, P z = ∑ z, hi W z - ∑ z, I z := Finset.sum_sub_distrib _ _
    rw [hi_sum, ← hj] at this; unfold tVal at this; linarith
  have hIm0 : 0 ≤ ∑ z, I z := Finset.sum_nonneg fun z _ => I0 z
  -- the half with the rest of the high side
  have cost1 : ee W.G (fun z => P z + (1 / 2 - j) / W.lam * lo W z) < (cExt : ℝ) := by
    refine lt_of_le_of_lt (uniform_half W P j
      (fun z => ⟨P0 z, by linarith [I0 z, split W z, lo_nn W z, (rfl : P z = hi W z - I z)]⟩)
      (fun z hz => by
        have : hi W z = 0 := by unfold hi; exact ite_eq_left hz
        exact le_antisymm (by linarith [I0 z, (rfl : P z = hi W z - I z)]) (P0 z))
      hj.symm (by linarith) (by linarith)) (lt_of_le_of_lt ?_ hc1)
    have e : ((1 / 2 - j) / W.lam) ^ 2 * W.uMass = (1 / 2 - j) ^ 2 * (W.uMass / W.lam ^ 2) := by field_simp
    rw [e]
    have g1 := mul_le_mul_of_nonneg_left huR (sq_nonneg (1 / 2 - j))
    have g2 : 0 ≤ (r - j) * ((1 / 2 - 3 * r / 2 - R) + 3 / 4 * (r - j) + (r + j) * R) :=
      mul_nonneg (by linarith) (by linarith [mul_nonneg (by linarith : 0 ≤ r + j) hR0])
    linarith
  -- the half with the independent part
  obtain ⟨y, hy⟩ : ∃ y, y = W.lam - 1 / 2 + j := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by linarith
  have cost2 : ee W.G (fun z => I z + y / W.lam * lo W z) < (cExt : ℝ) := by
    refine lt_of_le_of_lt ?_ (hc2 y hy0 (by linarith))
    rw [ee_add, ee_smul, lo_edges, Ie]
    have g1 : ∑ z, I z * nb W.G (fun z => y / W.lam * lo W z) z ≤ y * (1 / 2 - y) := by
      have : (1 / 2 - y) = ∑ z, I z := by rw [hIm, hy]; ring
      rw [this, Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [nb_smul]
      have g2 : y / W.lam * nb W.G (lo W) z ≤ y := by
        have := mul_le_mul_of_nonneg_left (nb_le_mass W.G (lo_nn W) z) (div_nonneg hy0 hlam.le)
        rw [lo_sum, div_mul_cancel₀ _ hlam.ne'] at this
        exact this
      have := mul_le_mul_of_nonneg_left g2 (I0 z)
      linarith
    have e : (y / W.lam) ^ 2 * W.uMass = y ^ 2 * (W.uMass / W.lam ^ 2) := by field_simp
    rw [e]
    have g3 := mul_le_mul_of_nonneg_left huR (sq_nonneg y)
    linarith
  have hαβ : (1 / 2 - j) / W.lam + y / W.lam = 1 := by rw [hy]; field_simp; ring
  have hα0 : 0 ≤ (1 / 2 - j) / W.lam := div_nonneg (by linarith) hlam.le
  have hβ0 : 0 ≤ y / W.lam := div_nonneg hy0 hlam.le
  obtain ⟨M, hM, hf⟩ := hF
  have hrest : ∀ z, W.w z - (P z + (1 / 2 - j) / W.lam * lo W z) = I z + y / W.lam * lo W z := fun z => by
    have : y / W.lam = 1 - (1 / 2 - j) / W.lam := by linarith
    rw [this, ← split W z]; simp only [P]; ring
  have h := hf.profile (x := fun z => P z + (1 / 2 - j) / W.lam * lo W z)
    (fun z => add_nonneg (P0 z) (mul_nonneg hα0 (lo_nn W z)))
    (fun z => by linarith [hrest z, add_nonneg (I0 z) (mul_nonneg hβ0 (lo_nn W z))])
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, lo_sum, ← hj, div_mul_cancel₀ _ hlam.ne']; ring)
  rw [funext hrest] at h
  exact absurd h (not_le.mpr ((max_lt cost1 cost2).trans hM))

end DHK4.Cover
