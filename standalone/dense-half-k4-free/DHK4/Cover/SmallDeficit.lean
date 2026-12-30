module

public import DHK4.Profile.PhiNonpos
public import DHK4.Shoulder.LowDeficit

/-! # The small deficit test, PROFILE section 2 (4) -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free DHK4.Cover.Parts DHK4.Shoulder
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- A high root with `x ≤ 1/2`, by the neighbourhood half with all its high neighbours. -/
theorem high_root_local (hF : W.FailsStrict (cExt : ℝ)) (he : 2 * FVal < eps W) {v : Fin k}
    (hv : ¬ W.deg v < 1 / 2) (hx : degH W v ≤ 1 / 2) :
    highT W v ≤ eps W / 2 - FVal / 4 + nb W.G (gapP W) v := by
  obtain ⟨r, hr, hr2, hgap⟩ := exists_gap_radius (eps W) he
  have hd := degH_add_degL W v
  have hv' := not_lt.mp hv
  obtain ⟨f, hf0, hf1, hf⟩ : ∃ f : ℝ, 0 ≤ f ∧ f ≤ 1 ∧ degH W v + f * degL W v = 1 / 2 := by
    have hB : 0 ≤ degL W v := by rw [← lo_nb]; exact nb_nonneg W.G (lo_nn W) v
    rcases hB.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨(1 / 2 - degH W v) / degL W v, div_nonneg (by linarith) h.le,
        (div_le_one h).mpr (by linarith), by rw [div_mul_cancel₀ _ h.ne']; ring⟩
  let P : Fin k → ℝ := fun u => if W.G.Adj v u then hi W u + f * lo W u else 0
  have hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u := fun u => by
    have h1 := hi_nn W u; have h2 := lo_nn W u; have h3 := split W u
    have h4 := mul_nonneg hf0 h2
    have h5 := mul_le_of_le_one_left h2 hf1
    simp only [P]
    split_ifs
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, W.w_nonneg u⟩
  have hN : ∀ u, ¬ W.G.Adj v u → P u = 0 := fun u hu => ite_eq_right hu
  have hm : ∑ u, P u = 1 / 2 := by
    have : ∑ u, P u = nb W.G (fun u => hi W u + f * lo W u) v := rfl
    rw [this, nb_add, nb_smul, hi_nb, lo_nb, hf]
  have h := scaled_half_first W v r P hF hv' hr hr2 hgap hP hN (by rw [hm]; exact hr2.le) hm.le
  have hman := mantel W.G (fun u => (hP u).1)
    (W.triFree_nbhd v fun u hu => by by_contra ha; exact hu (hN u ha))
  have hs : ∑ u, P u * (W.deg u - 1 / 2) = highT W v - f * nb W.G (gapP W) v := by
    rw [DHK4.Profile.highT_nb, ← nb_smul, ← nb_sub]
    unfold nb
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [P, gapP]
    split_ifs <;> ring
  rw [hs, hm] at h
  rw [hm] at hman
  have h1 := mul_le_of_le_one_left (nb_nonneg W.G (gapP_nn W) v) hf1
  linarith

theorem small_deficit : SmallDeficitSpec := by
  intro k W l e E g0 p hF hl hlh hlam1 he heε hεE hg0 hp hp2 hpl hq htest
  by_contra hcon
  push Not at hcon
  have hFp : 0 < FVal := Scaled.F_pos
  have hε : 2 * FVal < eps W := by linarith
  have hG := GVal_nonneg W
  set G := GVal W with hGdef
  set ε := eps W with hεdef
  set K := ε / 2 - FVal / 4 with hK
  have hK0 : 0 < K := by rw [hK]; linarith
  have hZe : ε + G = ZVal W := eps_add_G_eq_Z W
  have hOK : LowOK W p := lowOK_base W hF hε p hp (by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : ε + G ≤ E + g0) hp.le
    have h2 := mul_le_mul_of_nonneg_left hεE (sq_nonneg p)
    linarith)
  -- the pointwise bound at every vertex
  let i : ℝ := if l < 1 / 2 then 2 * K else 0
  have hi0 : 0 ≤ i := by simp only [i]; split_ifs <;> linarith
  have hpt : ∀ v, W.w v * highT W v ≤ K * W.w v + W.w v * nb W.G (gapP W) v
      + (ε + G - K) / p * gapP W v + i * (hi W v * (W.deg v - 1 / 2)) := by
    intro v
    have hnb := nb_nonneg W.G (gapP_nn W) v
    have hZK : 0 ≤ (ε + G - K) / p := div_nonneg (by rw [hK]; linarith) hp.le
    by_cases hv : W.deg v < 1 / 2
    · have e1 : hi W v = 0 := by unfold hi; exact ite_eq_left hv
      have e2 : gapP W v = W.w v * (1 / 2 - W.deg v) := by unfold gapP lo; rw [ite_eq_left hv]
      have h1 : highT W v ≤ K + nb W.G (gapP W) v + (ε + G - K) / p * (1 / 2 - W.deg v) := by
        have h2 := mul_nonneg hZK (by linarith : 0 ≤ 1 / 2 - W.deg v)
        rcases le_or_gt (1 / 2 - W.deg v) p with h | h
        · linarith [hOK v hv h]
        · have h3 := highT_le_Z W v
          rw [← hZe] at h3
          have h4 := mul_le_mul_of_nonneg_left h.le hZK
          rw [div_mul_cancel₀ _ hp.ne'] at h4
          linarith
      have := mul_le_mul_of_nonneg_left h1 (W.w_nonneg v)
      rw [e1, e2]; linarith
    · have e1 : hi W v = W.w v := by unfold hi; exact ite_eq_right hv
      have e2 : gapP W v = 0 := by unfold gapP lo; rw [ite_eq_right hv, zero_mul]
      have hY : 0 ≤ W.deg v - 1 / 2 := by linarith [not_lt.mp hv]
      have h1 : highT W v ≤ K + nb W.G (gapP W) v + i * (W.deg v - 1 / 2) := by
        rcases le_or_gt (degH W v) (1 / 2) with hx | hx
        · linarith [high_root_local W hF hε hv hx, mul_nonneg hi0 hY]
        · have hll : l < 1 / 2 := by
            have := degH_le_t W v; unfold tVal at this; linarith
          obtain ⟨r, hr, hr2, hgap⟩ := exists_gap_radius (eps W) hε
          have h2 := DHK4.Profile.T_right hF hv hr hr2 hgap hx.le
          have h3 : DHK4.Profile.KK (eps W) (1 / 2) = K := by unfold DHK4.Profile.KK; rw [hK]; ring
          rw [h3] at h2
          have hB : 0 ≤ degL W v := by rw [← lo_nb]; exact nb_nonneg W.G (lo_nn W) v
          have h4 := mul_le_mul_of_nonneg_left
            (by linarith [degH_add_degL W v] : degH W v - 1 / 2 ≤ W.deg v - 1 / 2) hK0.le
          have h5 : i = 2 * K := ite_eq_left hll
          rw [h5]; linarith
      have := mul_le_mul_of_nonneg_left h1 (W.w_nonneg v)
      rw [e1, e2]; linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt v
  have hZs : ∑ v, hi W v * (W.deg v - 1 / 2) = ε + G := DHK4.Profile.sum_excess W
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [W.w_sum, gapP_sum, hZs] at hsum
  -- `∫ d` over the gap mass
  have hgd : ∑ v, W.w v * nb W.G (gapP W) v ≤ G / 2 := by
    rw [pair_comm, hGdef, ← gapP_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← W.deg_eq]
    by_cases hv : W.deg v < 1 / 2
    · have := mul_le_mul_of_nonneg_left hv.le (gapP_nn W v); linarith
    · have : gapP W v = 0 := by unfold gapP lo; rw [ite_eq_right hv, zero_mul]
      simp [this]
  -- the left side, by symmetry and Cauchy-Schwarz
  have hleft : (ε + G) / 2 + (ε + G) ^ 2 / (1 - l) ≤ ∑ v, W.w v * highT W v := by
    have h1 : ∑ v, W.w v * highT W v
        = (ε + G) / 2 + ∑ v, hi W v * (W.deg v - 1 / 2) ^ 2 := by
      simp only [DHK4.Profile.highT_nb]
      rw [pair_comm, ← hZs, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← W.deg_eq]; ring
    have h2 := cauchy (hi_nn W) fun v => W.deg v - 1 / 2
    rw [hZs, hi_sum] at h2
    have h3 : 0 ≤ ∑ v, hi W v * (W.deg v - 1 / 2) ^ 2 :=
      Finset.sum_nonneg fun v _ => mul_nonneg (hi_nn W v) (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_right (by unfold tVal; linarith : tVal W ≤ 1 - l) h3
    rw [h1]
    have h5 : (ε + G) ^ 2 / (1 - l) ≤ ∑ v, hi W v * (W.deg v - 1 / 2) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  -- concavity in `G`
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun x => FVal / 4 + (ε + x) ^ 2 / (1 - l) - i * (ε + x)
      - (ε / 2 + x + FVal / 4) * x / p := ⟨_, rfl⟩
  have hφt : ∀ x, x = 0 ∨ x = g0 → 0 < φ x := fun x hx => by
    have h := htest x ε hx heε hεE
    have h2 : (if l < 1 / 2 then 2 * (ε / 2 - FVal / 4) * (ε + x) else 0) = i * (ε + x) := by
      simp only [i, hK]; split_ifs <;> ring
    rw [h2] at h; rw [hφ]; exact h
  have hφG : φ G ≤ 0 := by
    have e : (ε + G - K) / p * G = (ε / 2 + G + FVal / 4) * G / p := by rw [hK]; ring
    rw [e] at hsum
    rw [hφ]; dsimp only; linarith
  rcases hg0.eq_or_lt with h | h
  · have : G = 0 := le_antisymm (by linarith) hG
    exact absurd (hφt 0 (Or.inl rfl)) (not_lt.mpr (this ▸ hφG))
  · have h1 := hφt 0 (Or.inl rfl)
    have h2 := hφt g0 (Or.inr rfl)
    have hc : 1 / (1 - l) ≤ 1 / p := one_div_le_one_div_of_le hp hpl.le
    have key : g0 * φ G = (g0 - G) * φ 0 + G * φ g0
        + (1 / p - 1 / (1 - l)) * (g0 * (G * (g0 - G))) := by
      rw [hφ]; ring
    have h3 : 0 ≤ (1 / p - 1 / (1 - l)) * (g0 * (G * (g0 - G))) :=
      mul_nonneg (by linarith) (mul_nonneg h.le (mul_nonneg hG (by linarith)))
    have h4 : 0 < (g0 - G) * φ 0 + G * φ g0 := by
      rcases hG.eq_or_lt with h5 | h5
      · rw [← h5]; simpa using mul_pos h h1
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1.le) (mul_pos h5 h2)
    have h5 : g0 * φ G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.le hφG
    linarith

end DHK4.Cover
