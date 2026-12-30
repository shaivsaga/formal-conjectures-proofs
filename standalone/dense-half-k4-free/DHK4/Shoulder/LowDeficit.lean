module

public import DHK4.Shoulder.JointSign

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- The low degree gap as a profile. -/
noncomputable def gapP (u : Fin k) : ℝ := lo W u * (1 / 2 - W.deg u)

theorem gapP_nn (u : Fin k) : 0 ≤ gapP W u := by
  unfold gapP
  by_cases h : W.deg u < 1 / 2
  · exact mul_nonneg (lo_nn W u) (by linarith)
  · unfold lo
    rw [ite_eq_right h, zero_mul]

theorem gapP_sum : ∑ u, gapP W u = GVal W := by
  unfold gapP lo GVal
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

/-- Every low vertex with gap at most `p` satisfies the neighbourhood bound. -/
def LowOK (p : ℝ) : Prop :=
  ∀ v, W.deg v < 1 / 2 → 1 / 2 - W.deg v ≤ p →
    highT W v ≤ eps W / 2 - FVal / 4 + nb W.G (gapP W) v

theorem highT_le_Z (v : Fin k) : highT W v ≤ ZVal W := by
  have h0 : ∀ u, 0 ≤ Sign.excess W u := fun u => by
    change 0 ≤ Sign.high W u * (W.deg u - 1 / 2)
    by_cases hu : W.deg u < 1 / 2
    · rw [Sign.high_zero W u hu, zero_mul]
    · exact mul_nonneg (high_nn W u) (by linarith)
  rw [← signT_eq, ← sum_high_Y]
  exact nb_le_mass W.G h0 v

/-- Bootstrapping step: a lower bound `l` for the gap mass in the low neighbourhood improves
the threshold. -/
theorem lowOK_step (hF : W.FailsStrict (cExt : ℝ)) (he : 2 * FVal < eps W) (p l : ℝ)
    (hp0 : 0 < p)
    (hl : ∀ v, W.deg v < 1 / 2 → 1 / 2 - W.deg v ≤ p → l ≤ nb W.G (gapP W) v)
    (hq : (1 / 2 - p) ^ 2 / 4 + 2 * p * ((1 / 2 - p) / 2 + (eps W + GVal W - l)) +
        2 * p ^ 2 * (1 / 2 + eps W) < 4 * (cExt : ℝ) * (1 / 2 + p) ^ 2) : LowOK W p := by
  intro v hv hgp
  have hFp : 0 < FVal := Scaled.F_pos
  let P : Fin k → ℝ := fun u => if W.G.Adj v u then W.w u else 0
  have hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u := by
    intro u
    have := W.w_nonneg u
    dsimp only [P]
    split_ifs
    · exact ⟨this, le_rfl⟩
    · exact ⟨le_rfl, this⟩
  have hPm : ∑ u, P u = W.deg v := rfl
  have hPd : ∑ u, P u * (W.deg u - 1 / 2) = highT W v - nb W.G (gapP W) v := by
    unfold highT nb
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [P]
    unfold gapP lo
    by_cases ha : W.G.Adj v u <;> by_cases hu : W.deg u < 1 / 2
    · rw [ite_eq_left ha, ite_eq_right (fun h => h.2 hu), ite_eq_left ha, ite_eq_left hu]; ring
    · rw [ite_eq_left ha, ite_eq_left ⟨ha, hu⟩, ite_eq_left ha, ite_eq_right hu]; ring
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1), ite_eq_right ha]; ring
    · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1), ite_eq_right ha]; ring
  have hPd2 : ∑ u, P u * W.deg u = W.deg v / 2 + (highT W v - nb W.G (gapP W) v) := by
    have : ∑ u, P u * (W.deg u - 1 / 2) = (∑ u, P u * W.deg u) - (∑ u, P u) * (1 / 2) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [this, hPm] at hPd
    linarith
  have hm : ee W.G P ≤ (∑ u, P u) ^ 2 / 4 := by
    refine mantel W.G (fun u => (hP u).1) (W.triFree_nbhd v fun u hu => ?_)
    by_contra ha
    exact hu (by dsimp only [P]; rw [ite_eq_right ha])
  rw [hPm] at hm
  have hdn := W.deg_nonneg v
  have hTZ := highT_le_Z W v
  rw [← eps_add_G_eq_Z] at hTZ
  have hlv := hl v hv hgp
  set g := 1 / 2 - W.deg v with hg
  have hb : W.deg v = 1 / 2 - g := by rw [hg]; ring
  have hg0 : 0 < g := by rw [hg]; linarith
  have hden : W.density = 1 / 2 + eps W := by unfold eps; ring
  -- concavity in `g`
  have hconc : (1 / 2 - g) ^ 2 / 4 + 2 * g * ((1 / 2 - g) / 2 + (eps W + GVal W - l)) +
      2 * g ^ 2 * (1 / 2 + eps W) < 4 * (cExt : ℝ) * (1 / 2 + g) ^ 2 := by
    have hc4 : 4 * (cExt : ℝ) = FVal + 1 / 4 := by unfold FVal; ring
    rw [hc4] at hq ⊢
    set z := eps W + GVal W - l
    have h1 : 0 < (p - g) * (FVal / 4) + g * ((FVal + 1 / 4) * (1 / 2 + p) ^ 2 -
        ((1 / 2 - p) ^ 2 / 4 + 2 * p * ((1 / 2 - p) / 2 + z) + 2 * p ^ 2 * (1 / 2 + eps W))) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith))
        (mul_pos hg0 (by linarith))
    have h2 : 0 ≤ g * (p - g) * p * (2 * eps W - FVal) :=
      mul_nonneg (mul_nonneg (mul_nonneg hg0.le (by linarith)) hp0.le) (by linarith)
    have h3 : p * ((FVal + 1 / 4) * (1 / 2 + g) ^ 2 -
        ((1 / 2 - g) ^ 2 / 4 + 2 * g * ((1 / 2 - g) / 2 + z) + 2 * g ^ 2 * (1 / 2 + eps W))) =
        (p - g) * (FVal / 4) + g * ((FVal + 1 / 4) * (1 / 2 + p) ^ 2 -
        ((1 / 2 - p) ^ 2 / 4 + 2 * p * ((1 / 2 - p) / 2 + z) + 2 * p ^ 2 * (1 / 2 + eps W))) +
        g * (p - g) * p * (2 * eps W - FVal) := by ring
    have h4 := (mul_pos_iff_of_pos_left hp0).mp (h3 ▸ (by linarith : (0 : ℝ) < _ + _))
    linarith
  have h2 : (1 - 2 * ∑ u, P u) ^ 2 * W.density / 2 +
      (1 - 2 * ∑ u, P u) * (∑ u, P u * W.deg u) + ee W.G P <
      4 * (cExt : ℝ) * (1 - ∑ u, P u) ^ 2 := by
    rw [hPm, hPd2, hden]
    rw [hb] at hm ⊢
    have h5 : g * (highT W v - nb W.G (gapP W) v) ≤ g * (eps W + GVal W - l) :=
      mul_le_mul_of_nonneg_left (by linarith) hg0.le
    have e1 : (1 - (1 / 2 - g)) = 1 / 2 + g := by ring
    rw [e1]
    linarith
  have h := scaled_half_of_second W P hF hP (by rw [hPm]; linarith) h2
  rw [hPd, hPm] at h
  have h6 : 1 / 4 ≤ (1 - W.deg v) ^ 2 := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 hFp.le
  linarith

/-- First use of the step, with no gap information. -/
theorem lowOK_base (hF : W.FailsStrict (cExt : ℝ)) (he : 2 * FVal < eps W) (p : ℝ)
    (hp0 : 0 < p)
    (hq : (1 / 2 - p) ^ 2 / 4 + 2 * p * ((1 / 2 - p) / 2 + (eps W + GVal W)) +
        2 * p ^ 2 * (1 / 2 + eps W) < 4 * (cExt : ℝ) * (1 / 2 + p) ^ 2) : LowOK W p :=
  lowOK_step W hF he p 0 hp0 (fun v _ _ => nb_nonneg W.G (gapP_nn W) v) (by simpa using hq)

/-- Each low vertex has a large gap or misses much high mass: `κ` stands for `1/δ₀`. -/
theorem low_pointwise {p κ b : ℝ} (hp : 0 < p) (hOK : LowOK W p) (hκ : 0 ≤ κ)
    (hb : ∀ u, W.deg u - 1 / 2 ≤ b) (hκb : b ≤ κ * (eps W / 2 + FVal / 4))
    (hc : 0 < eps W / 2 + FVal / 4) (v : Fin k) (hv : W.deg v < 1 / 2) :
    p ≤ (1 / 2 - W.deg v) + p * κ * missDelta W v := by
  have hd := missDelta_nn W v
  have hpk := mul_nonneg (mul_nonneg hp.le hκ) hd
  rcases le_or_gt (1 / 2 - W.deg v) p with h | h
  · have h1 := hOK v hv h
    have h2 := Z_sub_highT_le W v b hb
    have h3 : nb W.G (gapP W) v ≤ GVal W := by
      rw [← gapP_sum]; exact nb_le_mass W.G (gapP_nn W) v
    rw [← eps_add_G_eq_Z] at h2
    change _ ≤ missDelta W v * b at h2
    have h4 := mul_le_mul_of_nonneg_left hκb hd
    have h5 : 1 * (eps W / 2 + FVal / 4) ≤
        (κ * missDelta W v) * (eps W / 2 + FVal / 4) := by linarith
    have h6 := le_of_mul_le_mul_right h5 hc
    have h7 := mul_le_mul_of_nonneg_left h6 hp.le
    linarith
  · linarith

/-- The gap mass seen by a low vertex. -/
theorem gap_nbhd {p κ : ℝ} (hl : 1 / 2 < W.lam) (hp : 0 < p) (hκ : 0 ≤ κ)
    (hpt : ∀ v, W.deg v < 1 / 2 → p ≤ (1 / 2 - W.deg v) + p * κ * missDelta W v) (v : Fin k) :
    p * (W.deg v - tVal W - κ * DVal W) ≤ nb W.G (gapP W) v := by
  have hpk : 0 ≤ p * κ := mul_nonneg hp.le hκ
  have h1 : p * degL W v ≤ nb W.G (gapP W) v +
      p * κ * nb W.G (fun u => lo W u * missDelta W u) v := by
    rw [← lo_nb, ← nb_smul, ← nb_smul, ← nb_add]
    refine nb_mono W.G (fun u => ?_) v
    unfold gapP
    by_cases hu : W.deg u < 1 / 2
    · have := mul_le_mul_of_nonneg_left (hpt u hu) (lo_nn W u)
      linarith
    · unfold lo
      rw [ite_eq_right hu]
      simp
  have h2 : nb W.G (fun u => lo W u * missDelta W u) v ≤ DVal W := by
    rw [DVal_eq_low W hl]
    exact nb_le_mass W.G (fun u => mul_nonneg (lo_nn W u) (missDelta_nn W u)) v
  have h3 := mul_le_mul_of_nonneg_left h2 hpk
  have h4 : p * (W.deg v - tVal W) ≤ p * degL W v :=
    mul_le_mul_of_nonneg_left (by linarith [degH_add_degL W v, degH_le_t W v]) hp.le
  linarith

/-- The low-root test: `lam ≤ D/δ₀ + G/p`. -/
theorem low_root {p κ : ℝ} (hl : 1 / 2 < W.lam)
    (hpt : ∀ v, W.deg v < 1 / 2 → p ≤ (1 / 2 - W.deg v) + p * κ * missDelta W v) :
    p * W.lam ≤ GVal W + p * κ * DVal W := by
  rw [DVal_eq_low W hl, ← gapP_sum, ← lo_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  unfold gapP
  by_cases hv : W.deg v < 1 / 2
  · have := mul_le_mul_of_nonneg_left (hpt v hv) (lo_nn W v)
    linarith
  · unfold lo
    rw [ite_eq_right hv]
    simp

/-- The low-side deficit as a lower bound for `∫_H n Y`. -/
theorem low_deficit (hl : 1 / 2 < W.lam) {p q : ℝ} (hOK : LowOK W p)
    (hqt : tVal W ≤ q) (hqp : eps W / 2 + GVal W + FVal / 4 ≤ q * p) (z : ℝ) :
    (eps W + GVal W) / 2 - W.lam * (eps W / 2 - FVal / 4) - aVal W * GVal W - p * DVal W -
        q * GVal W + 2 * z * GVal W - z ^ 2 * W.lam ≤
      ∑ v, Sign.high W v * ((degH W v - (W.deg v - 1 / 2)) * (W.deg v - 1 / 2)) := by
  have hq0 : 0 ≤ q := by
    refine le_trans ?_ hqt
    rw [← Sign.sum_high]
    exact Finset.sum_nonneg fun u _ => high_nn W u
  -- integral of `highT` over the low side
  have hT : ∑ v, lo W v * highT W v = (eps W + GVal W) / 2 -
      ∑ v, Sign.high W v * ((degH W v - (W.deg v - 1 / 2)) * (W.deg v - 1 / 2)) := by
    have h1 : ∑ v, lo W v * highT W v = ∑ v, Sign.excess W v * degL W v := by
      have := pair_comm W.G (lo W) (Sign.excess W)
      simp_rw [lo_nb] at this
      rw [← this]
      exact Finset.sum_congr rfl fun v _ => by rw [← signT_eq]; rfl
    have h2 : (eps W + GVal W) / 2 = ∑ v, Sign.high W v * (W.deg v - 1 / 2) * (1 / 2) := by
      rw [← Finset.sum_mul, sum_high_Y, eps_add_G_eq_Z]; ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    change Sign.high W v * (W.deg v - 1 / 2) * degL W v = _
    have : degL W v = W.deg v - degH W v := by linarith [degH_add_degL W v]
    rw [this]; ring
  have hγ : ∑ v, lo W v * nb W.G (gapP W) v = ∑ v, gapP W v * degL W v := by
    rw [pair_comm]
    simp_rw [lo_nb]
  have hpoint : ∀ v, lo W v * highT W v ≤ lo W v * (eps W / 2 - FVal / 4) +
      lo W v * nb W.G (gapP W) v - gapP W v * degL W v +
      (aVal W * gapP W v + p * (lo W v * missDelta W v) + q * gapP W v -
        (2 * z * gapP W v - z ^ 2 * lo W v)) := by
    intro v
    by_cases hv : W.deg v < 1 / 2
    · have hw := lo_nn W v
      have hd := missDelta_nn W v
      have hdt : missDelta W v ≤ q := by
        have : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
        unfold missDelta
        linarith
      have hγn := nb_nonneg W.G (gapP_nn W) v
      have hB : degL W v = aVal W + missDelta W v - (1 / 2 - W.deg v) := by
        unfold missDelta aVal tVal
        linarith [degH_add_degL W v]
      have hsq := sq_nonneg (1 / 2 - W.deg v - z)
      have main : highT W v ≤ (eps W / 2 - FVal / 4) + nb W.G (gapP W) v -
          (1 / 2 - W.deg v) * degL W v + (aVal W * (1 / 2 - W.deg v) + p * missDelta W v +
          q * (1 / 2 - W.deg v) - (2 * z * (1 / 2 - W.deg v) - z ^ 2)) := by
        rw [hB]
        set g := 1 / 2 - W.deg v with hg
        have hg0 : 0 < g := by rw [hg]; linarith
        rcases le_or_gt g p with h | h
        · have h1 := hOK v hv h
          have h2 := mul_le_mul_of_nonneg_right h hd
          have h3 := mul_nonneg hq0 hg0.le
          linarith
        · have h1 := highT_le_Z W v
          rw [← eps_add_G_eq_Z] at h1
          have h2 := mul_le_mul_of_nonneg_right hdt (sub_nonneg.mpr h.le)
          linarith
      have := mul_le_mul_of_nonneg_left main hw
      unfold gapP at this ⊢
      linarith
    · have h0 : lo W v = 0 := by unfold lo; rw [ite_eq_right hv]
      unfold gapP
      rw [h0]
      simp
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpoint v
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at hsum
  rw [hT, hγ, lo_sum, gapP_sum, ← DVal_eq_low W hl] at hsum
  linarith

end DHK4.Shoulder
