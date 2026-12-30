module

public import DHK4.Cover.ScaledHalf

@[expose] public section

namespace DHK4.Shoulder
open DenseHalfK4Free DHK4.Cover

noncomputable def highT {k : ℕ} (W : WeightedK4Free k) (v : Fin k) : ℝ :=
  ∑ u, if W.G.Adj v u ∧ ¬ (W.deg u < 1 / 2) then W.w u * (W.deg u - 1 / 2) else 0

theorem highT_le {k : ℕ} (W : WeightedK4Free k) (v : Fin k) (r f : ℝ)
    (hF : W.FailsStrict (cExt : ℝ)) (hv : 1 / 2 ≤ W.deg v) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hgap : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hrb : r ≤ degH W v + f * degL W v) (hb : degH W v + f * degL W v ≤ 1 / 2) :
    highT W v ≤ eps W / 2 - FVal * (1 - (degH W v + f * degL W v)) ^ 2 + f * GVal W := by
  let P : Fin k → ℝ := fun u =>
    if W.G.Adj v u then (if W.deg u < 1 / 2 then f * W.w u else W.w u) else 0
  have hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u := by
    intro u
    by_cases ha : W.G.Adj v u
    · by_cases hl : W.deg u < 1 / 2
      · dsimp [P]
        rw [ite_eq_left ha, ite_eq_left hl]
        exact ⟨mul_nonneg hf0 (W.w_nonneg u),
          mul_le_of_le_one_left (W.w_nonneg u) hf1⟩
      · dsimp [P]
        rw [ite_eq_left ha, ite_eq_right hl]
        exact ⟨W.w_nonneg u, le_rfl⟩
    · dsimp [P]
      rw [ite_eq_right ha]
      exact ⟨le_rfl, W.w_nonneg u⟩
  have hN : ∀ u, ¬ W.G.Adj v u → P u = 0 := by
    intro u ha
    dsimp [P]
    rw [ite_eq_right ha]
  have hsupp : ∀ u, P u ≠ 0 → W.G.Adj v u := by
    intro u hu
    by_contra ha
    exact hu (hN u ha)
  let A : Fin k → ℝ := fun u => if W.G.Adj v u ∧ ¬ (W.deg u < 1 / 2) then W.w u else 0
  let L : Fin k → ℝ := fun u => if W.G.Adj v u ∧ W.deg u < 1 / 2 then W.w u else 0
  have hp : ∀ u, P u = A u + f * L u := by
    intro u
    by_cases ha : W.G.Adj v u
    · by_cases hl : W.deg u < 1 / 2
      · dsimp [P, A, L]
        rw [ite_eq_left ha, ite_eq_left hl,
          ite_eq_right (fun h => h.2 hl),
          ite_eq_left ⟨ha, hl⟩]
        ring
      · dsimp [P, A, L]
        rw [ite_eq_left ha, ite_eq_right hl,
          ite_eq_left ⟨ha, hl⟩,
          ite_eq_right (fun h => hl h.2)]
        ring
    · dsimp [P, A, L]
      rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1),
        ite_eq_right (fun h => ha h.1)]
      ring
  have hmass : (∑ u, P u) = degH W v + f * degL W v := by
    calc
      (∑ u, P u) = ∑ u, (A u + f * L u) := by
        apply Finset.sum_congr rfl
        intro u hu
        exact hp u
      _ = (∑ u, A u) + f * ∑ u, L u := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = degH W v + f * degL W v := by rfl
  have hhalf := scaled_half_first W v r P hF hv hr hr2 hgap hP hN
    (by simpa [hmass] using hrb) (by simpa [hmass] using hb)
  have hmantel : ee W.G P ≤ (∑ u, P u) ^ 2 / 4 :=
    mantel W.G (fun u => (hP u).1) (W.triFree_nbhd v hsupp)
  have hlocal :
      (∑ u, if W.G.Adj v u ∧ W.deg u < 1 / 2 then
        W.w u * (1 / 2 - W.deg u) else 0) ≤ GVal W := by
    unfold GVal
    apply Finset.sum_le_sum
    intro u hu
    by_cases hleft : W.G.Adj v u ∧ W.deg u < 1 / 2
    · have hlow : W.deg u < 1 / 2 := hleft.2
      rw [ite_eq_left hleft, ite_eq_left hlow]
    · rw [ite_eq_right hleft]
      by_cases hlow : W.deg u < 1 / 2
      · rw [ite_eq_left hlow]
        exact mul_nonneg (W.w_nonneg u) (by linarith [W.deg_nonneg u])
      · rw [ite_eq_right hlow]
  let A' : Fin k → ℝ := fun u => if W.G.Adj v u ∧ ¬ (W.deg u < 1 / 2) then
    W.w u * (W.deg u - 1 / 2) else 0
  let L' : Fin k → ℝ := fun u => if W.G.Adj v u ∧ W.deg u < 1 / 2 then
    W.w u * (1 / 2 - W.deg u) else 0
  have hpoint : ∀ u, P u * (W.deg u - 1 / 2) = A' u - f * L' u := by
    intro u
    by_cases ha : W.G.Adj v u
    · by_cases hl : W.deg u < 1 / 2
      · dsimp [P, A', L']
        rw [ite_eq_left ha, ite_eq_left hl,
          ite_eq_right (fun h => h.2 hl),
          ite_eq_left ⟨ha, hl⟩]
        ring
      · dsimp [P, A', L']
        rw [ite_eq_left ha, ite_eq_right hl,
          ite_eq_left ⟨ha, hl⟩,
          ite_eq_right (fun h => hl h.2)]
        ring
    · dsimp [P, A', L']
      rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1),
        ite_eq_right (fun h => ha h.1)]
      ring
  have hcost :
      (∑ u, P u * (W.deg u - 1 / 2)) = highT W v - f *
        (∑ u, if W.G.Adj v u ∧ W.deg u < 1 / 2 then
          W.w u * (1 / 2 - W.deg u) else 0) := by
    calc
      (∑ u, P u * (W.deg u - 1 / 2)) = ∑ u, (A' u - f * L' u) := by
        apply Finset.sum_congr rfl
        intro u hu
        exact hpoint u
      _ = (∑ u, A' u) - f * ∑ u, L' u := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = highT W v - f *
          (∑ u, if W.G.Adj v u ∧ W.deg u < 1 / 2 then
            W.w u * (1 / 2 - W.deg u) else 0) := by
        rfl
  rw [hmass] at hhalf hmantel
  rw [hcost] at hhalf
  have hfG := mul_le_mul_of_nonneg_left hlocal hf0
  linarith

end DHK4.Shoulder
