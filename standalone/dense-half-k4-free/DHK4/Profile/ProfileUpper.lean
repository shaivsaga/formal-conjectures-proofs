module

public import DHK4.Profile.MomentSpec

/-! # PROFILE (6): the clique bound on `zH - P` gives `U' ≤ U` -/

@[expose] public section

namespace DHK4.Profile
open DenseHalfK4Free DHK4.Cover
open scoped BigOperators

private theorem high_profile_upper_core {k : ℕ} (W : WeightedK4Free k)
    {P : Fin k → ℝ} {z w0 : ℝ}
    (hP : ∀ v, 0 ≤ P v ∧ P v ≤ W.w v)
    (hSupp : ∀ v, W.deg v < 1 / 2 → P v = 0)
    (hz : 1 ≤ z) (hw0 : w0 ≤ W.wMass) :
    ee W.G P ≤
      (∑ v, P v) ^ 2 / 3 + z *
        ((∑ v, P v * degH W v) - 2 * tVal W * (∑ v, P v) / 3) +
        z ^ 2 * (tVal W ^ 2 / 3 - w0) := by
  let H : Fin k → ℝ := fun v => if ¬ W.deg v < 1 / 2 then W.w v else 0
  let Q : Fin k → ℝ := fun v => z * H v - P v
  have hz0 : 0 ≤ z := by linarith
  have hQ : ∀ v, 0 ≤ Q v := by
    intro v
    by_cases hl : W.deg v < 1 / 2
    · have hp0 := hP v |>.1
      change 0 ≤ z * H v - P v
      rw [show H v = 0 by
        dsimp [H]
        rw [ite_eq_right (not_not_intro hl)], hSupp v hl]
      simp
    · have hw := W.w_nonneg v
      have hp := hP v
      change 0 ≤ z * H v - P v
      rw [show H v = W.w v by
        dsimp [H]
        rw [ite_eq_left hl]]
      nlinarith
  have hHsum : (∑ v, H v) = tVal W := by
    unfold H tVal WeightedK4Free.lam
    rw [show (∑ v : Fin k, if ¬ W.deg v < 1 / 2 then W.w v else 0) =
        1 - (∑ v : Fin k, if W.deg v < 1 / 2 then W.w v else 0) by
      have hs := hsplit W
      nlinarith]
  have hHnb : ∀ v, nb W.G H v = degH W v := by
    intro v
    unfold H degH nb
    apply Finset.sum_congr rfl
    intro u hu
    by_cases ha : W.G.Adj v u <;> simp [ha]
  have hHmass : ee W.G H = W.wMass := by
    unfold WeightedK4Free.wMass
    rw [WeightedK4Free.edgeMass_eq]
    apply congrArg (ee W.G)
    funext v
    by_cases hl : W.deg v < 1 / 2
    · dsimp [H]
      rw [ite_eq_right (not_not_intro hl), ite_eq_left hl]
      ring
    · dsimp [H]
      rw [ite_eq_left hl, ite_eq_right hl]
      ring
  have hcross : (∑ v, P v * nb W.G H v) = ∑ v, P v * degH W v := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [hHnb]
  have hQmass : (∑ v, Q v) = z * tVal W - ∑ v, P v := by
    unfold Q
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hHsum]
  have hQclique := clique_bound W hQ
  have hcrossz : (∑ v, P v * nb W.G (fun u => z * H u) v) =
      z * (∑ v, P v * degH W v) := by
    calc
      (∑ v, P v * nb W.G (fun u => z * H u) v) =
          ∑ v, P v * (z * nb W.G H v) := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [nb_smul]
      _ = ∑ v, z * (P v * nb W.G H v) := by
            apply Finset.sum_congr rfl
            intro v hv
            ring
      _ = z * (∑ v, P v * nb W.G H v) := by
            rw [Finset.mul_sum]
      _ = z * (∑ v, P v * degH W v) := by rw [hcross]
  have hQee : ee W.G Q = z ^ 2 * W.wMass + ee W.G P -
      z * (∑ v, P v * degH W v) := by
    unfold Q
    rw [ee_sub, ee_smul, hHmass]
    rw [hcrossz]
  rw [hQmass, hQee] at hQclique
  have hmain : ee W.G P ≤
      (∑ v, P v) ^ 2 / 3 + z *
        ((∑ v, P v * degH W v) - 2 * tVal W * (∑ v, P v) / 3) +
        z ^ 2 * (tVal W ^ 2 / 3 - W.wMass) := by
    linarith
  calc
    ee W.G P ≤
        (∑ v, P v) ^ 2 / 3 + z *
          ((∑ v, P v * degH W v) - 2 * tVal W * (∑ v, P v) / 3) +
          z ^ 2 * (tVal W ^ 2 / 3 - W.wMass) := hmain
    _ ≤ _ := by
      have hzsq : 0 ≤ z ^ 2 := sq_nonneg z
      nlinarith

theorem weighted_profile_upper_proof : WeightedProfileUpperSpec := by
  intro k W _ P z w0 hP hSupp hz hw0
  dsimp
  rcases hz with rfl | hz
  · simpa using (clique_bound W (fun v => (hP v).1))
  · exact high_profile_upper_core W hP hSupp hz hw0

end DHK4.Profile
