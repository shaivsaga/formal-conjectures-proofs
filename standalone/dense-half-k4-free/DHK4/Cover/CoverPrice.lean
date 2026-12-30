module

public import DHK4.Cover.ZNonneg
public import DHK4.Shoulder.CoverFloor

/-! # Prices of low profiles and the cover floors, UPPER_PROOF (4) and (5) -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free DHK4.Cover.Parts DHK4.Shoulder
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

theorem Q_le_c : QCoord W ≤ (cExt : ℝ) := by
  have h1 := eps_add_G_eq_Z W
  have h2 := DHK4.Profile.ZVal_nn W
  have h3 := GVal_nonneg W
  unfold QCoord CVal; linarith

/-- The first inequality of (4). -/
theorem price_first (hF : W.FailsStrict (cExt : ℝ)) (hl : 1 / 2 < W.lam) {P : Fin k → ℝ}
    (hP0 : ∀ v, 0 ≤ P v) (hP1 : ∀ v, P v ≤ lo W v) {b : ℝ} (hb : ∑ v, P v = b) (hab : aVal W ≤ b) :
    (∑ v, P v * degL W v) - aVal W / b * ee W.G P ≤ b * WCoord W := by
  have ha : 0 < aVal W := sub_pos.mpr hl
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨y, hy⟩ : ∃ y, y = aVal W / b := ⟨_, rfl⟩
  have hy0 : 0 < y := hy ▸ div_pos ha hb0
  have hy1 : y ≤ 1 := hy ▸ (div_le_one hb0).mpr hab
  have hyb : y * b = aVal W := by rw [hy]; exact div_mul_cancel₀ _ hb0.ne'
  have hWa := w_identity W hl
  have hu := (coord W hl).1
  have hQ := Q_le_c W
  obtain ⟨M, hM, hf⟩ := hF
  have hx0 : ∀ v, 0 ≤ hi W v + y * P v := fun v => add_nonneg (hi_nn W v) (mul_nonneg hy0.le (hP0 v))
  have hx1 : ∀ v, hi W v + y * P v ≤ W.w v := fun v => by
    linarith [split W v, hP1 v, mul_le_of_le_one_left (hP0 v) hy1]
  have h := hM.trans_le (hf.profile hx0 hx1 (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hb, hi_sum, hyb]; unfold tVal aVal; ring))
  have e : (fun v => W.w v - (hi W v + y * P v)) = fun v => lo W v - y * P v :=
    funext fun v => by linarith [split W v]
  rw [e, ee_add, ee_smul, hi_edges, ee_sub, ee_smul, lo_edges, pair_comm] at h
  have e1 : ∑ v, y * P v * nb W.G (lo W) v = y * ∑ v, P v * degL W v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [lo_nb]; ring
  have e2 : ∑ v, y * P v * nb W.G (hi W) v ≤ y * (b / 2 - ∑ v, P v * degL W v) := by
    rw [← hb, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hi_nb, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hy0.le
    by_cases hv : W.deg v < 1 / 2
    · have := mul_le_mul_of_nonneg_left
        (by linarith [degH_add_degL W v] : degH W v ≤ 1 / 2 - degL W v) (hP0 v)
      linarith
    · have h2 := hP1 v
      unfold lo at h2
      rw [ite_eq_right hv] at h2
      rw [le_antisymm h2 (hP0 v)]; simp
  rw [e1] at h
  rw [← hy]
  refine le_of_mul_le_mul_left ?_ hy0
  have e3 : y * (b * WCoord W) = aVal W * WCoord W := by rw [← hyb]; ring
  have e4 : y * (b / 2) = aVal W / 2 := by rw [← hyb]; ring
  rw [e3]
  rcases lt_max_iff.mp h with h | h
  · linarith
  · linarith

theorem cover_price : CoverPriceSpec := by
  intro k W P hF hl hP hPh b
  have hb : ∑ v, P v = b := rfl
  clear_value b
  have ha : 0 < aVal W := sub_pos.mpr hl
  have hP0 : ∀ v, 0 ≤ P v := fun v => (hP v).1
  have hP1 : ∀ v, P v ≤ lo W v := fun v => by
    unfold lo
    split_ifs with h
    · exact (hP v).2
    · exact (hPh v h).le
  refine ⟨price_first W hF hl hP0 hP1 hb, ?_⟩
  have e : (fun v => if W.deg v < 1 / 2 then W.w v - P v else 0) = fun v => lo W v - P v := by
    funext v; unfold lo
    split_ifs with h
    · rfl
    · rw [hPh v h, sub_zero]
  rw [e]
  have main : ∀ {P' : Fin k → ℝ} {b' : ℝ}, (∀ v, 0 ≤ P' v) → (∀ v, P' v ≤ lo W v) → ∑ v, P' v = b' →
      aVal W ≤ b' → W.uMass - ee W.G (fun v => lo W v - P' v) ≤ b' * WCoord W := by
    intro P' b' h0 h1 hb' hab
    have h := price_first W hF hl h0 h1 hb' hab
    have h2 := ee_sub W.G (lo W) P'
    have h3 : ∑ v, P' v * nb W.G (lo W) v = ∑ v, P' v * degL W v :=
      Finset.sum_congr rfl fun v _ => by rw [lo_nb]
    rw [lo_edges, h3] at h2
    have h4 := mul_le_of_le_one_left (ee_nonneg W.G h0)
      ((div_le_one (lt_of_lt_of_le ha hab)).mpr hab)
    linarith
  rcases le_total (aVal W) b with hab | hab
  · rw [max_eq_right hab]; exact main hP0 hP1 hb hab
  · rw [max_eq_left hab]
    -- enlarge `P` inside the low side to mass `a`
    have hbl : b < W.lam := by unfold aVal at hab; linarith
    obtain ⟨y, hy⟩ : ∃ y, y = (aVal W - b) / (W.lam - b) := ⟨_, rfl⟩
    have hd : 0 < W.lam - b := by linarith
    have hy0 : 0 ≤ y := hy ▸ div_nonneg (by linarith) hd.le
    have hy1 : y ≤ 1 := hy ▸ (div_le_one hd).mpr (by unfold aVal; linarith)
    have hyd : y * (W.lam - b) = aVal W - b := by rw [hy]; exact div_mul_cancel₀ _ hd.ne'
    have hr : ∀ v, 0 ≤ lo W v - P v := fun v => sub_nonneg.mpr (hP1 v)
    have h := main (P' := fun v => P v + y * (lo W v - P v)) (b' := aVal W)
      (fun v => add_nonneg (hP0 v) (mul_nonneg hy0 (hr v)))
      (fun v => by linarith [mul_le_of_le_one_left (hr v) hy1])
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hb, lo_sum, hyd]; ring) le_rfl
    have e2 : (fun v => lo W v - (P v + y * (lo W v - P v))) = fun v => (1 - y) * (lo W v - P v) :=
      funext fun v => by ring
    rw [e2, ee_smul] at h
    have h2 : (1 - y) ^ 2 * ee W.G (fun v => lo W v - P v) ≤ ee W.G (fun v => lo W v - P v) :=
      mul_le_of_le_one_left (ee_nonneg W.G hr) (by nlinarith)
    linarith

theorem tau_floor : TauFloorSpec := by
  intro k W hF hl hC
  have ha : 0 < aVal W := sub_pos.mpr hl
  have hu := (coord W hl).1
  refine ⟨fun hQ S hS => ?_, fun hQ S hS => ?_, tau_two_u W, tau_edge W hl⟩
  · have hW : 0 < WCoord W := by
      have h := z_nonneg W hF hl
      have : 0 < 4 * W.lam * CVal W := by positivity
      linarith
    have hP1 := onS_le W S
    have h := (cover_price W (onS W S) hF hl
      (fun v => ⟨onS_nn W S v, (hP1 v).trans (by linarith [split W v, hi_nn W v])⟩)
      (fun v hv => onS_low W hv)).2
    have e : (fun v => if W.deg v < 1 / 2 then W.w v - onS W S v else 0) = fun v => 1 * (lo W v - onS W S v) := by
      funext v; rw [one_mul]; unfold lo
      split_ifs with h
      · rfl
      · rw [onS_low W h, sub_zero]
    rw [e, rest_ee W hS 1, onS_mass W hS] at h
    rcases le_total (aVal W) (coverWeight W S) with h2 | h2
    · rw [max_eq_right h2] at h
      have h3 : aVal W + QCoord W / WCoord W = W.uMass / WCoord W := by rw [hu]; field_simp
      rw [h3, div_le_iff₀ hW]; linarith
    · rw [max_eq_left h2] at h; linarith
  · rcases le_total (aVal W) (coverWeight W S) with h2 | h2
    · have : QCoord W / (2 * CVal W) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hQ (by linarith)
      linarith
    · -- the independent rest of the low side has mass at least `1/2`
      have hr : ∀ v, 0 ≤ lo W v - onS W S v := fun v => sub_nonneg.mpr (onS_le W S v)
      have hm : ∑ v, (lo W v - onS W S v) = W.lam - coverWeight W S := by
        rw [Finset.sum_sub_distrib, lo_sum, onS_mass W hS]
      obtain ⟨d, hd⟩ : ∃ d, d = W.lam - coverWeight W S := ⟨_, rfl⟩
      have hd2 : 1 / 2 ≤ d := by rw [hd]; unfold aVal at h2; linarith
      rw [← hd] at hm
      have hb := DHK4.Profile.half_part W hF hr
        (fun v => by linarith [split W v, hi_nn W v, onS_nn W S v]) hm hd2
      have h0 : ee W.G (fun v => lo W v - onS W S v) = 0 := by simpa only [one_mul] using rest_ee W hS 1
      rw [h0, mul_zero, add_zero] at hb
      have hg : d / 2 - GVal W ≤ ∑ v, (lo W v - onS W S v) * W.deg v := by
        rw [← hm, Finset.sum_div]
        unfold GVal
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hv : W.deg v < 1 / 2
        · have h5 := mul_le_mul_of_nonneg_right
            (by linarith [split W v, hi_nn W v, onS_nn W S v] : lo W v - onS W S v ≤ W.w v)
            (by linarith : 0 ≤ 1 / 2 - W.deg v)
          rw [ite_eq_left hv]; linarith
        · have h6 : lo W v = 0 := by unfold lo; exact ite_eq_right hv
          rw [ite_eq_right hv, onS_low W hv, h6]; simp
      have hc : (0 : ℝ) < (cExt : ℝ) := by norm_num [cExt]
      have hdp : 0 < d := by linarith
      rcases lt_max_iff.mp hb with hb | hb
      · linarith
      · have h7 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1 / (2 * d))
        have h8 : 1 / (2 * d) * (d / 2 - GVal W) = 1 / 4 - GVal W / (2 * d) := by field_simp; ring
        rw [h8] at h7
        have h9 : CVal W < GVal W / (2 * d) := by unfold CVal eps; linarith
        rw [lt_div_iff₀ (by positivity)] at h9
        have h10 : QCoord W / (2 * CVal W) ≤ coverWeight W S - aVal W := by
          rw [div_le_iff₀ (by positivity)]
          have : coverWeight W S - aVal W = 1 / 2 - d := by rw [hd]; unfold aVal; ring
          rw [this]; unfold QCoord; linarith
        linarith

end DHK4.Cover
