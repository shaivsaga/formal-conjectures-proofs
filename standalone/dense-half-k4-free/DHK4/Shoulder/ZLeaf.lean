module

public import DHK4.Shoulder.Checker3
public import DHK4.Shoulder.Save3

/-! The leaf for small `w` (paper, section 9). -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts DHK4.Cover.Scaled
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- The whole neighbourhood of a vertex as a profile. -/
theorem nb_prof (v u : Fin k) :
    nbH W v u + 1 * nbL W v u = if W.G.Adj v u then W.w u else 0 := by
  unfold nbH nbL
  split_ifs
  · linarith [split W u]
  · ring

/-- Cost of a neighbourhood whose high part may exceed half of it. -/
theorem nbhd_cost (v : Fin k) (κ : ℝ) (hκ : 0 ≤ κ) :
    ee W.G (fun u => nbH W v u + 1 * nbL W v u) ≤ W.deg v ^ 2 / 4 -
      2 * κ * (degH W v - W.deg v / 2) + κ ^ 2 + W.wMass := by
  have hA0 := nbH_nn W v
  have hJ0 := nbL_nn W v
  have hdeg := degH_add_degL W v
  have hw : ee W.G (nbH W v) ≤ W.wMass := by
    have h5 := ee_add W.G (nbH W v) (fun u => hi W u - nbH W v u)
    have e2 : (fun u => nbH W v u + (hi W u - nbH W v u)) = hi W := by funext u; ring
    have h0 : ∀ u, 0 ≤ hi W u - nbH W v u := fun u => by
      unfold nbH; split_ifs
      · linarith
      · linarith [hi_nn W u]
    have h1 := ee_nonneg W.G h0
    have h2 : 0 ≤ ∑ u, nbH W v u * nb W.G (fun u => hi W u - nbH W v u) u :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hA0 u) (nb_nonneg W.G h0 u)
    rw [e2, hi_edges] at h5
    linarith
  have hA := ee_nonneg W.G hA0
  rcases le_total (degH W v) (degL W v) with h | h
  · have hm := mantel W.G (x := fun u => nbH W v u + 1 * nbL W v u)
      (fun u => add_nonneg (hA0 u) (mul_nonneg zero_le_one (hJ0 u)))
      (W.triFree_nbhd v fun u hu => by
        by_contra ha
        exact hu (by rw [nb_prof, ite_eq_right ha]))
    have e : ∑ u, (nbH W v u + 1 * nbL W v u) = W.deg v := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, nbH_mass, nbL_mass]; linarith
    rw [e] at hm
    have := mul_nonneg hκ (by linarith : 0 ≤ W.deg v / 2 - degH W v)
    linarith [sq_nonneg κ]
  · set A := nbH W v
    set J := nbL W v
    have hB0 : 0 ≤ degL W v := by
      rw [← nbL_mass]; exact Finset.sum_nonneg fun u _ => hJ0 u
    have hTJ : TriFreeOn W.G J := W.triFree_nbhd v fun u hu => nbL_supp W hu
    have hwm := weighted_mantel W.G (y := J) (z := fun u => degH W v - nb W.G A u) (f := 1)
      (β := degL W v) hJ0 hTJ
      (fun u _ => by
        have h1 : nb W.G A u ≤ ∑ z, A z := nb_le_mass W.G hA0 u
        rw [nbH_mass] at h1
        linarith) zero_le_one hB0
      (fun a c ha hc hac => by
        have h1 : nb W.G A a + nb W.G A c ≤ degH W v := by
          rw [← nbH_mass]
          unfold nb
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hu : A u = 0
          · have hu' : nbH W v u = 0 := hu
            rw [hu, hu']; simp
          by_cases h1 : W.G.Adj a u
          · have h2 : ¬ W.G.Adj c u := fun h2 =>
              W.no_k4 (nbL_supp W ha) (nbL_supp W hc) (nbH_supp W hu).1 hac h1 h2
            rw [ite_eq_left h1, ite_eq_right h2, add_zero]
          · rw [ite_eq_right h1, zero_add]
            split_ifs
            · exact le_rfl
            · exact hA0 u
        linarith)
    rw [nbL_mass] at hwm
    have e1 : ∑ u, J u * (degH W v - nb W.G A u) =
        degH W v * degL W v - ∑ u, J u * nb W.G A u := by
      rw [← nbL_mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [e1] at hwm
    have h3 := ee_add W.G A (fun u => 1 * J u)
    have e2 : (fun u => 1 * J u) = J := by funext u; ring
    simp only [e2] at h3
    rw [pair_comm] at h3
    have e3 : W.deg v ^ 2 / 4 = degH W v * degL W v + (degH W v - W.deg v / 2) ^ 2 := by
      rw [← hdeg]; ring
    rw [h3, e3]
    linarith [sq_nonneg (degH W v - W.deg v / 2 - κ)]

/-- Every low vertex has a large gap or misses much high mass. -/
theorem low_z (hF : W.FailsStrict (cExt : ℝ)) (he : 2 * FVal < eps W) {b κ p l σ ρ : ℝ}
    (hb0 : 0 < b) (hb : ∀ u, W.deg u - 1 / 2 ≤ b) (hκ : 0 < κ)
    (hl : ∀ v, W.deg v < 1 / 2 → 1 / 2 - W.deg v ≤ p → l ≤ nb W.G (gapP W) v)
    (hσ : 2 * (eps W + GVal W - l) - FVal - κ + (2 * eps W - FVal) * p ≤ σ) (hσ0 : 0 < σ)
    (hρ : ρ ≤ FVal / 4 + 2 * κ * (tVal W - 1 / 4) - κ ^ 2 - W.wMass)
    (hσp : ρ ≤ σ * p) (hρb : ρ * b ≤ 2 * κ * (eps W / 2 + FVal / 4)) (v : Fin k)
    (hv : W.deg v < 1 / 2) :
    ρ ≤ σ * (1 / 2 - W.deg v) + 2 * κ * missDelta W v := by
  have hFp : 0 < FVal := Scaled.F_pos
  have hδ := missDelta_nn W v
  have hg0 : 0 < 1 / 2 - W.deg v := by linarith
  rcases le_or_gt (1 / 2 - W.deg v) p with hp | hp
  swap
  · have := mul_le_mul_of_nonneg_left hp.le hσ0.le
    have := mul_nonneg hκ.le hδ
    linarith
  set P : Fin k → ℝ := fun u => nbH W v u + 1 * nbL W v u with hP
  have hPe : ∀ u, P u = if W.G.Adj v u then W.w u else 0 := nb_prof W v
  have hP01 : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u := by
    intro u
    rw [hPe]
    have := W.w_nonneg u
    split_ifs
    · exact ⟨this, le_rfl⟩
    · exact ⟨le_rfl, this⟩
  have hPm : ∑ u, P u = W.deg v := by
    simp_rw [hPe]; rfl
  have hPd : ∑ u, P u * (W.deg u - 1 / 2) = highT W v - nb W.G (gapP W) v := by
    unfold highT nb
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hPe]
    unfold gapP lo
    by_cases ha : W.G.Adj v u <;> by_cases hu : W.deg u < 1 / 2
    · rw [ite_eq_left ha, ite_eq_right (fun h => h.2 hu), ite_eq_left ha, ite_eq_left hu]; ring
    · rw [ite_eq_left ha, ite_eq_left ⟨ha, hu⟩, ite_eq_left ha, ite_eq_right hu]; ring
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1), ite_eq_right ha]; ring
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1), ite_eq_right ha]; ring
  have hTZ := highT_le_Z W v
  rw [← eps_add_G_eq_Z] at hTZ
  have hlv := hl v hv hp
  have hZT := Z_sub_highT_le W v b hb
  rw [← eps_add_G_eq_Z] at hZT
  change _ ≤ missDelta W v * b at hZT
  set g := 1 / 2 - W.deg v with hg
  have hd : W.deg v = 1 / 2 - g := by rw [hg]; ring
  rcases alternative W P hF hP01 (by rw [hPm]; exact hv.le) with h | h
  · -- the first side is expensive: `highT` is small, so `v` misses much
    have h1 := rearrange W P h
    have hm := mantel W.G (fun u => (hP01 u).1) (W.triFree_nbhd v fun u hu => by
      by_contra ha
      exact hu (by rw [hPe, ite_eq_right ha]))
    rw [hPd, hPm] at h1
    rw [hPm] at hm
    have h2 : 1 / 4 ≤ (1 - W.deg v) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hFp.le
    have h4 : nb W.G (gapP W) v ≤ GVal W := by
      rw [← gapP_sum]; exact nb_le_mass W.G (gapP_nn W) v
    have h5 : eps W / 2 + FVal / 4 ≤ missDelta W v * b := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 2 * κ)
    have h7 : ρ * b ≤ 2 * κ * missDelta W v * b := by linarith
    have h8 := le_of_mul_le_mul_right h7 hb0
    have := mul_nonneg hσ0.le hg0.le
    linarith
  · have hc := nbhd_cost W v κ hκ.le
    change ee W.G P ≤ _ at hc
    have hPd2 : ∑ u, P u * W.deg u = W.deg v / 2 + (highT W v - nb W.G (gapP W) v) := by
      have : ∑ u, P u * (W.deg u - 1 / 2) = (∑ u, P u * W.deg u) - (∑ u, P u) * (1 / 2) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [this, hPm] at hPd
      linarith
    have hden : W.density = 1 / 2 + eps W := by unfold eps; ring
    have hc4 : 4 * (cExt : ℝ) = FVal + 1 / 4 := by unfold FVal; ring
    rw [hPm, hPd2, hden, hc4] at h
    have hj : degH W v = tVal W - missDelta W v := by unfold missDelta; ring
    rw [hj, hd] at hc
    rw [hd] at h
    have h5 : g * (highT W v - nb W.G (gapP W) v) ≤ g * (eps W + GVal W - l) :=
      mul_le_mul_of_nonneg_left (by linarith) hg0.le
    have h6 := mul_le_mul_of_nonneg_left hσ hg0.le
    have h7 : g * ((2 * eps W - FVal) * g) ≤ g * ((2 * eps W - FVal) * p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by linarith)) hg0.le
    linarith

theorem zrun_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {Yb κ p : ℚ} {b : ℝ} (g : Good C)
    (I : InC W C) (R : Root W C (Yb : ℝ) b) (hκ : 0 < κ)
    (hR0 : 0 < FQ / 4 + 2 * κ * ((1 - C.h1) - 1 / 4) - κ ^ 2 - C.w1)
    (hRb : (FQ / 4 + 2 * κ * ((1 - C.h1) - 1 / 4) - κ ^ 2 - C.w1) * Yb ≤
      2 * κ * (C.e0 / 2 + FQ / 4)) (hp : 0 < p) (ls : List ℤ) : ∀ l : ℚ,
    (∀ v, W.deg v < 1 / 2 → 1 / 2 - W.deg v ≤ p → (l : ℝ) ≤ nb W.G (gapP W) v) →
    zrun C κ p l ls = true → False := by
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have he : 2 * FVal < eps W := lt_of_lt_of_le g.e I.e0
  have hFp : 0 < FVal := Scaled.F_pos
  set ρq := FQ / 4 + 2 * κ * ((1 - C.h1) - 1 / 4) - κ ^ 2 - C.w1 with hρq
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hρ0 : (0 : ℝ) < ρq := by exact_mod_cast hR0
  have hRb' := (Rat.cast_le (K := ℝ)).mpr hRb
  push_cast [FQ_cast] at hRb'
  have hρ : (ρq : ℝ) ≤ FVal / 4 + 2 * κ * (tVal W - 1 / 4) - (κ : ℝ) ^ 2 - W.wMass := by
    rw [hρq]; push_cast [FQ_cast]
    have : (1 : ℝ) - C.h1 ≤ tVal W := by unfold tVal; linarith [I.h1]
    linarith [mul_le_mul_of_nonneg_left this hκ'.le, I.w1]
  have hD := D1_ge W hl I
  have hDn := D_nn W hl
  -- one step
  have step : ∀ (l : ℚ) (sp : ℚ), (∀ v, W.deg v < 1 / 2 → 1 / 2 - W.deg v ≤ p →
      (l : ℝ) ≤ nb W.G (gapP W) v) →
      sp = 2 * (C.e1 + C.G1 - l) - FQ - κ + (2 * C.e1 - FQ) * p → 0 < sp → ρq ≤ sp * p →
      ∀ v, W.deg v < 1 / 2 → (ρq : ℝ) / sp ≤ (1 / 2 - W.deg v) +
        (ρq : ℝ) / sp * (2 * κ / ρq) * missDelta W v := by
    intro l sp hls hsp h0 h1 v hv
    have h0' : (0 : ℝ) < sp := by exact_mod_cast h0
    have h1' := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at h1'
    have hsp' : (sp : ℝ) = 2 * (C.e1 + C.G1 - l) - FVal - κ + (2 * C.e1 - FVal) * p := by
      rw [hsp]; push_cast [FQ_cast]; ring
    have h2 := low_z W hF he (b := b) (κ := κ) (p := p) (l := l) (σ := sp) (ρ := ρq) R.pos R.exc
      hκ' hls (by
        rw [hsp']
        linarith [I.e1, I.G1, mul_le_mul_of_nonneg_right I.e1 hp'.le]) h0' hρ h1' (by
        have := mul_le_mul_of_nonneg_left R.le hρ0.le
        have := mul_le_mul_of_nonneg_left I.e0 hκ'.le
        linarith) v hv
    have e : (ρq : ℝ) / sp * (2 * κ / ρq) = 2 * κ / sp := by field_simp
    rw [e, div_le_iff₀ h0']
    have : ((1 / 2 - W.deg v) + 2 * κ / sp * missDelta W v) * sp =
        sp * (1 / 2 - W.deg v) + 2 * κ * missDelta W v := by field_simp
    rw [this]
    exact h2
  induction ls with
  | nil =>
    intro l hls h
    simp only [zrun, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have hs := step l _ hls rfl h0 h1
    set sp := 2 * (C.e1 + C.G1 - l) - FQ - κ + (2 * C.e1 - FQ) * p
    have h0' : (0 : ℝ) < sp := by exact_mod_cast h0
    have h3 := low_root W hl hs
    have h2 : sp * C.G1 + 2 * κ * C.D1 < C.h0 * ρq := h2
    have h2' := (Rat.cast_lt (K := ℝ)).mpr h2
    push_cast at h2'
    have e : (ρq : ℝ) / sp * (2 * κ / ρq) = 2 * κ / sp := by field_simp
    rw [e] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 h0'.le
    have e1 : (sp : ℝ) * (ρq / sp * W.lam) = ρq * W.lam := by field_simp
    have e2 : (sp : ℝ) * (GVal W + 2 * κ / sp * DVal W) = sp * GVal W + 2 * κ * DVal W := by
      field_simp
    rw [e1, e2] at h4
    have h5 := mul_le_mul_of_nonneg_left I.G1 h0'.le
    have h6 := mul_le_mul_of_nonneg_left hD (by linarith : (0 : ℝ) ≤ 2 * κ)
    have h7 := mul_le_mul_of_nonneg_left I.h0 hρ0.le
    linarith
  | cons n ls ih =>
    intro l hls h
    simp only [zrun, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
    have hs := step l _ hls rfl h0 h1
    set sp := 2 * (C.e1 + C.G1 - l) - FQ - κ + (2 * C.e1 - FQ) * p
    have h0' : (0 : ℝ) < sp := by exact_mod_cast h0
    refine ih _ (fun v hv hvp => ?_) h3
    have h4 := gap_nbhd W hl (div_pos hρ0 h0') (div_nonneg (by linarith) hρ0.le) hs v
    refine le_trans ?_ h4
    have h2 : val n * sp ≤ ρq * (C.h0 - 1 / 2 - p) - 2 * κ * C.D1 := h2
    have h2' := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at h2'
    have e : (ρq : ℝ) / sp * (W.deg v - tVal W - 2 * κ / ρq * DVal W) =
        (ρq * (W.deg v - tVal W) - 2 * κ * DVal W) / sp := by field_simp
    rw [e, le_div_iff₀ h0']
    have h5 : (C.h0 : ℝ) - 1 / 2 - p ≤ W.deg v - tVal W := by unfold tVal; linarith [I.h0]
    have h6 := mul_le_mul_of_nonneg_left h5 hρ0.le
    have h7 := mul_le_mul_of_nonneg_left hD (by linarith : (0 : ℝ) ≤ 2 * κ)
    linarith

theorem zOK_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {Yb : ℤ} {κ p : ℚ} {ls : List ℤ}
    (I : InC W C) (h : zOK C Yb κ p ls = true) : False := by
  simp only [zOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨g, b, R⟩ := rootOK_sound W hF h1 I
  refine zrun_sound W hF g I R h2 h5 h6 h3 ls 0 (fun v _ _ => ?_) h7
  rw [Rat.cast_zero]
  exact nb_nonneg W.G (gapP_nn W) v

end DHK4.Shoulder
