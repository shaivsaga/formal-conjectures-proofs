module

public import DHK4.Profile.MomentSpec
public import DHK4.Cover.Coords
public import DHK4.Shoulder.RootCap

/-! # The four lower bounds for the internal high cost, PROFILE section 2 -/

@[expose] public section

namespace DHK4.Profile
open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts DHK4.Shoulder
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

theorem missM_nn (v : Fin k) : 0 ≤ missM W v := by
  unfold missM; linarith [degL_le_lam W v]

theorem DVal_nn : 0 ≤ DVal W := by
  rw [← high_missing]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hi_nn W v) (missM_nn W v)

theorem uMass_nn : 0 ≤ W.uMass := by rw [← lo_edges]; exact ee_nonneg W.G (lo_nn W)

theorem ZVal_nn : 0 ≤ ZVal W := by
  unfold ZVal
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg (W.w_nonneg v) (by linarith)

theorem high_degree_sum : ∑ v, hi W v * W.deg v = 2 * W.wMass + W.vMass := by
  have h1 : W.density = ∑ v, lo W v * W.deg v + ∑ v, hi W v * W.deg v := by
    unfold WeightedK4Free.density
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [← split W v]; ring
  rw [low_degree_sum, density_parts] at h1
  linarith

/-- Cost of a scaled part and of its complement. -/
theorem scaled_part (x : Fin k → ℝ) (q : ℝ) :
    ee W.G (fun v => q * x v) = q ^ 2 * ee W.G x ∧
    ee W.G (fun v => W.w v - q * x v)
      = W.density / 2 - q * ∑ v, x v * W.deg v + q ^ 2 * ee W.G x := by
  refine ⟨ee_smul W.G q x, ?_⟩
  rw [ee_sub W.G W.w (fun v => q * x v), ee_smul, W.density_eq]
  have : ∑ v, q * x v * nb W.G W.w v = q * ∑ v, x v * W.deg v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [W.deg_eq]; ring
  rw [this]; ring

/-- Failure on the half `x / (2 * mass)`. -/
theorem half_part {x : Fin k → ℝ} (hF : W.FailsStrict (cExt : ℝ)) (h0 : ∀ v, 0 ≤ x v)
    (h1 : ∀ v, x v ≤ W.w v) {y : ℝ} (hy : ∑ v, x v = y) (hy2 : 1 / 2 ≤ y) :
    (cExt : ℝ) < max ((1 / (2 * y)) ^ 2 * ee W.G x)
      (W.density / 2 - 1 / (2 * y) * ∑ v, x v * W.deg v + (1 / (2 * y)) ^ 2 * ee W.G x) := by
  obtain ⟨M, hM, hf⟩ := hF
  have hq0 : 0 ≤ 1 / (2 * y) := by positivity
  have hq1 : 1 / (2 * y) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h := hf.profile (x := fun v => 1 / (2 * y) * x v) (fun v => mul_nonneg hq0 (h0 v))
    (fun v => (mul_le_of_le_one_left (h0 v) hq1).trans (h1 v))
    (by rw [← Finset.mul_sum, hy]; field_simp)
  rw [(scaled_part W x _).1, (scaled_part W x _).2] at h
  exact hM.trans_le h

theorem high_cost_lower : HighCostLowerBoundsSpec := by
  intro k W h e G hF hh he hG h0 h1
  have hd := density_parts W
  have hg := deficit W
  have hu := uMass_nn W
  have hZ := eps_add_G_eq_Z W
  have hZ0 := ZVal_nn W
  have hG0 := GVal_nonneg W
  have hD := DVal_nn W
  unfold DVal tVal at hD
  rw [← hh] at hg hD
  rw [← hG] at hg hZ hG0
  rw [← he] at hZ
  have he' : e = W.density - 1 / 2 := he
  refine ⟨by linarith, by linarith, fun h2 => ?_, fun h2 => ?_⟩
  · have hm : ∑ v, hi W v = 1 - h := by rw [hi_sum, hh]; rfl
    have hb := half_part W hF (hi_nn W) (fun v => by linarith [split W v, lo_nn W v]) hm (by linarith)
    rw [hi_edges, high_degree_sum] at hb
    have ht : 0 < 1 - h := by linarith
    have hs : 2 * W.wMass + W.vMass = (e + G) + (1 - h) / 2 := by linarith
    have h3 : W.density / 2 - 1 / (2 * (1 - h)) * (2 * W.wMass + W.vMass) ≤ 0 := by
      rw [hs]
      have e1 : 1 / (2 * (1 - h)) * ((e + G) + (1 - h) / 2) = (e + G) / (2 * (1 - h)) + 1 / 4 := by
        field_simp; ring
      have h4 : (e + G) / 2 ≤ (e + G) / (2 * (1 - h)) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
      rw [e1]; linarith
    rw [max_eq_left (by linarith)] at hb
    have e2 : (1 / (2 * (1 - h))) ^ 2 * W.wMass = W.wMass / (4 * (1 - h) ^ 2) := by field_simp; ring
    rw [e2, lt_div_iff₀ (by positivity)] at hb
    linarith
  · have hm : ∑ v, lo W v = h := by rw [lo_sum, hh]
    have hb := half_part W hF (lo_nn W) (fun v => by linarith [split W v, hi_nn W v]) hm h2
    rw [lo_edges, low_degree_sum] at hb
    have hs : 2 * W.uMass + W.vMass = h / 2 - G := by linarith
    rw [hs] at hb
    have e1 : W.density / 2 - 1 / (2 * h) * (h / 2 - G) = e / 2 + G / (2 * h) := by
      rw [he']; field_simp; ring
    have e2 : (1 / (2 * h)) ^ 2 * W.uMass = W.uMass / (4 * h ^ 2) := by field_simp; ring
    rw [e1, e2] at hb
    -- the target is `4h²(c - e/2) ≤ u + 2hG`
    have key : 4 * h ^ 2 * ((cExt : ℝ) - e / 2) ≤ W.uMass + 2 * h * G := by
      rcases lt_max_iff.mp hb with hb | hb
      · rw [lt_div_iff₀ (by positivity)] at hb
        have h5 : 0 ≤ h * (e + G) := mul_nonneg h0.le (by linarith)
        have h6 : 0 ≤ h * (1 - h) * G := mul_nonneg (mul_nonneg h0.le (by linarith)) hG0
        have h7 : 0 ≤ h * (h * (e + G)) := mul_nonneg h0.le h5
        linarith
      · have h5 : e / 2 + G / (2 * h) + W.uMass / (4 * h ^ 2)
            = (2 * h ^ 2 * e + 2 * h * G + W.uMass) / (4 * h ^ 2) := by field_simp; ring
        rw [h5, lt_div_iff₀ (by positivity)] at hb
        linarith
    have h8 : W.uMass = W.wMass + ((h - 1 / 2) - e) / 2 - G := by linarith
    rw [h8] at key
    linarith

/-- `u ≥ 0` and the clique bound on the high part, PROFILE section 2. -/
theorem GVal_upper : GVal W ≤ tVal W ^ 2 / 3 + (aVal W - eps W) / 2 := by
  have h1 := clique_bound W (hi_nn W)
  rw [hi_edges, hi_sum] at h1
  have := density_parts W; have := deficit W; have := uMass_nn W
  unfold aVal eps
  linarith

end DHK4.Profile
