module

public import DHK4.Cover.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Threshold rounding: one threshold does at least as well as the average -/

@[expose] public section

namespace DHK4.Cover.Round
open MeasureTheory
open scoped BigOperators

noncomputable def stp (m θ : ℝ) : ℝ := if θ ≤ m then 1 else 0

theorem stp_antitone (m : ℝ) : Antitone (stp m) := by
  intro a b hab
  unfold stp
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hab.trans h1) h2
  · norm_num
  · exact le_rfl

theorem stp_int (m a b : ℝ) : IntervalIntegrable (stp m) volume a b :=
  (stp_antitone m).intervalIntegrable

theorem stp_int' (κ m a b : ℝ) : IntervalIntegrable (fun θ => stp m (κ - θ)) volume a b := by
  refine Monotone.intervalIntegrable fun x y hxy => stp_antitone m ?_
  linarith

theorem stp_integral {κ m : ℝ} (hκ : 0 < κ) (hm : 0 ≤ m) : ∫ θ in (0:ℝ)..κ, stp m θ = min κ m := by
  rcases le_total κ m with h | h
  · have : ∫ θ in (0:ℝ)..κ, stp m θ = ∫ _ in (0:ℝ)..κ, (1:ℝ) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le hκ.le] at hθ
      unfold stp
      exact ite_eq_left (hθ.2.trans h)
    rw [this, min_eq_left h]; simp
  · have h1 := intervalIntegral.integral_indicator (f := fun _ : ℝ => (1:ℝ)) (μ := volume)
      (show m ∈ Set.Icc 0 κ from ⟨hm, h⟩)
    have h2 : (Set.indicator {x : ℝ | x ≤ m} fun _ => (1:ℝ)) = stp m := by
      funext θ; unfold stp; simp [Set.indicator]
    rw [h2] at h1
    rw [h1, min_eq_right h]; simp

theorem exists_threshold {k : ℕ} {w m : Fin k → ℝ} (hm : ∀ v, 0 ≤ m v) {κ B0 : ℝ} (hκ : 0 < κ)
    (h : ∑ v, w v * min 1 (m v / κ) ≤ B0) :
    ∃ θ, 0 < θ ∧ θ ≤ κ / 2 ∧ ∑ v, w v * (stp (m v) θ + stp (m v) (κ - θ)) ≤ 2 * B0 := by
  let F : ℝ → ℝ := fun θ => ∑ v, w v * (stp (m v) θ + stp (m v) (κ - θ))
  have hsym : ∀ θ, F (κ - θ) = F θ := fun θ => by
    simp only [F, sub_sub_cancel]
    exact Finset.sum_congr rfl fun v _ => by rw [add_comm]
  suffices hs : ∃ θ ∈ Set.Ioo 0 κ, F θ ≤ 2 * B0 by
    obtain ⟨θ, hθ, hF⟩ := hs
    rcases le_total θ (κ / 2) with h1 | h1
    · exact ⟨θ, hθ.1, h1, hF⟩
    · exact ⟨κ - θ, by linarith [hθ.2], by linarith, by rw [← hsym] at hF; exact hF⟩
  by_contra hcon
  push Not at hcon
  have hi : ∀ v, IntervalIntegrable (fun θ => w v * (stp (m v) θ + stp (m v) (κ - θ))) volume 0 κ :=
    fun v => ((stp_int (m v) 0 κ).add (stp_int' κ (m v) 0 κ)).const_mul (w v)
  have hFi : IntervalIntegrable F volume 0 κ := by
    have := IntervalIntegrable.sum Finset.univ fun v _ => hi v
    convert this using 1
    funext θ; simp [F]
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun θ => F θ - 2 * B0)
    (hFi.sub intervalIntegrable_const) (fun θ hθ => sub_pos.mpr (hcon θ hθ)) hκ
  have hone : ∀ v, ∫ θ in (0:ℝ)..κ, w v * (stp (m v) θ + stp (m v) (κ - θ)) = 2 * κ * (w v * min 1 (m v / κ)) := by
    intro v
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (stp_int (m v) 0 κ) (stp_int' κ (m v) 0 κ),
      intervalIntegral.integral_comp_sub_left (stp (m v)) κ, sub_self, sub_zero, stp_integral hκ (hm v)]
    have : min κ (m v) = κ * min 1 (m v / κ) := by
      rw [mul_min_of_nonneg _ _ hκ.le, mul_one, mul_div_cancel₀ _ hκ.ne']
    rw [this]; ring
  rw [intervalIntegral.integral_sub hFi intervalIntegrable_const, intervalIntegral.integral_const] at hpos
  have hF : ∫ θ in (0:ℝ)..κ, F θ = 2 * κ * ∑ v, w v * min 1 (m v / κ) := by
    simp only [F]
    rw [intervalIntegral.integral_finsetSum fun v _ => hi v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => hone v
  rw [hF, sub_zero, smul_eq_mul] at hpos
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * κ)
  linarith

end DHK4.Cover.Round
