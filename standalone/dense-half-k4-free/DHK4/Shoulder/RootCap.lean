module

public import DHK4.Cover.Supply
public import DHK4.Shoulder.NeighbourT

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free
open DHK4.Cover
open scoped BigOperators

theorem eps_add_G_eq_Z {k : ℕ} (W : WeightedK4Free k) :
    eps W + GVal W = ZVal W := by
  unfold eps GVal ZVal
  have hs : (∑ v : Fin k, W.w v * (1 / 2 : ℝ)) = 1 / 2 := by
    calc
      (∑ v : Fin k, W.w v * (1 / 2 : ℝ)) =
          (∑ v : Fin k, W.w v) * (1 / 2 : ℝ) := by
            rw [Finset.sum_mul]
      _ = 1 / 2 := by rw [W.w_sum]; ring
  have hd : W.density = ∑ v : Fin k, W.w v * W.deg v := rfl
  rw [hd]
  have hpoint : ∀ v : Fin k,
      W.w v * W.deg v - W.w v * (1 / 2 : ℝ) +
          (if W.deg v < 1 / 2 then W.w v * (1 / 2 - W.deg v) else 0) =
        (if ¬ (W.deg v < 1 / 2) then W.w v * (W.deg v - 1 / 2) else 0) := by
    intro v
    by_cases h : W.deg v < 1 / 2
    · rw [ite_eq_left h, ite_eq_right (not_not_intro h)]
      ring
    · rw [ite_eq_right h, ite_eq_left h]
      ring
  have hsum : (∑ v : Fin k, (W.w v * W.deg v - W.w v * (1 / 2 : ℝ) +
        (if W.deg v < 1 / 2 then W.w v * (1 / 2 - W.deg v) else 0))) =
      ∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then
        W.w v * (W.deg v - 1 / 2) else 0 := by
    apply Finset.sum_congr rfl
    intro v hv
    exact hpoint v
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  linarith

theorem high_excess_le {k : ℕ} (W : WeightedK4Free k) (b : ℝ)
    (hb : ∀ v, ¬ (W.deg v < 1 / 2) → W.deg v - 1 / 2 ≤ b) :
    ZVal W ≤ tVal W * b := by
  unfold ZVal tVal
  have hsplit :
      (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v else 0) +
        (∑ v : Fin k, if W.deg v < 1 / 2 then W.w v else 0) = 1 := by
    have hp : ∀ v : Fin k,
        (if ¬ (W.deg v < 1 / 2) then W.w v else 0) +
          (if W.deg v < 1 / 2 then W.w v else 0) = W.w v := by
      intro v
      by_cases h : W.deg v < 1 / 2 <;> simp_all
    calc
      (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v else 0) +
          (∑ v : Fin k, if W.deg v < 1 / 2 then W.w v else 0) =
          ∑ v : Fin k, ((if ¬ (W.deg v < 1 / 2) then W.w v else 0) +
            (if W.deg v < 1 / 2 then W.w v else 0)) := by
              rw [Finset.sum_add_distrib]
      _ = ∑ v : Fin k, W.w v := by
            apply Finset.sum_congr rfl
            intro v hv
            exact hp v
      _ = 1 := W.w_sum
  have hterm : ∀ v : Fin k,
      (if ¬ (W.deg v < 1 / 2) then W.w v * (W.deg v - 1 / 2) else 0) ≤
        (if ¬ (W.deg v < 1 / 2) then W.w v * b else 0) := by
    intro v
    by_cases h : W.deg v < 1 / 2
    · rw [ite_eq_right (not_not_intro h), ite_eq_right (not_not_intro h)]
    · have hprod := mul_le_mul_of_nonneg_left (hb v h) (W.w_nonneg v)
      rw [ite_eq_left h, ite_eq_left h]
      exact hprod
  have hsumle :
      (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then
        W.w v * (W.deg v - 1 / 2) else 0) ≤
      ∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v * b else 0 := by
    apply Finset.sum_le_sum
    intro v hv
    exact hterm v
  have hmul :
      (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v * b else 0) =
        (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v else 0) * b := by
    calc
      (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v * b else 0) =
          ∑ v : Fin k, (if ¬ (W.deg v < 1 / 2) then W.w v else 0) * b := by
            apply Finset.sum_congr rfl
            intro v hv
            by_cases h : W.deg v < 1 / 2
            · rw [ite_eq_right (not_not_intro h), ite_eq_right (not_not_intro h)]
              ring
            · rw [ite_eq_left h, ite_eq_left h]
      _ = (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v else 0) * b := by
            rw [Finset.sum_mul]
  calc
    (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then
        W.w v * (W.deg v - 1 / 2) else 0)
      ≤ (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v * b else 0) := hsumle
    _ = (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v else 0) * b := hmul
    _ = (1 - W.lam) * b := by
      have hl : (∑ v : Fin k, if W.deg v < 1 / 2 then W.w v else 0) = W.lam := rfl
      have hh : (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v else 0) =
          1 - W.lam := by
        linarith [hsplit, hl]
      rw [hh]

def RootCapSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (b : ℝ),
    W.FailsStrict (cExt : ℝ) →
    1 / 2 < W.lam → W.lam < 1 → 2 * FVal < eps W →
    0 < b →
    (∀ v, ¬ (W.deg v < 1 / 2) → W.deg v - 1 / 2 ≤ b) →
    b + (eps W / 2 + FVal / 4) / b ≤ 1 / 2 - GVal W / W.lam →
    eps W + GVal W ≤ tVal W * b

theorem degH_add_degL {k : ℕ} (W : WeightedK4Free k) (v : Fin k) :
    degH W v + degL W v = W.deg v := by
  unfold degH degL WeightedK4Free.deg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> first | linarith | (exfalso; tauto)

theorem degL_le_lam {k : ℕ} (W : WeightedK4Free k) (v : Fin k) : degL W v ≤ W.lam := by
  unfold degL WeightedK4Free.lam
  refine Finset.sum_le_sum fun u _ => ?_
  have := W.w_nonneg u
  split_ifs <;> linarith

theorem degH_le_t {k : ℕ} (W : WeightedK4Free k) (v : Fin k) : degH W v ≤ tVal W := by
  have hs : ∀ u, (if W.G.Adj v u ∧ ¬ (W.deg u < 1 / 2) then W.w u else 0) ≤
      W.w u - (if W.deg u < 1 / 2 then W.w u else 0) := by
    intro u
    have := W.w_nonneg u
    split_ifs <;> linarith
  have := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hs u
  rw [Finset.sum_sub_distrib, W.w_sum] at this
  exact this

theorem highMass_eq {k : ℕ} (W : WeightedK4Free k) :
    (∑ u, if ¬ (W.deg u < 1 / 2) then W.w u else 0) = tVal W := by
  have h : tVal W = (∑ u, W.w u) - ∑ u, if W.deg u < 1 / 2 then W.w u else 0 := by
    rw [W.w_sum]; rfl
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> linarith

theorem GVal_nonneg {k : ℕ} (W : WeightedK4Free k) : 0 ≤ GVal W := by
  unfold GVal
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs with h
  · exact mul_nonneg (W.w_nonneg v) (by linarith)
  · exact le_rfl

/-- The high excess that `v` does not see is at most `b` times the high mass it misses. -/
theorem Z_sub_highT_le {k : ℕ} (W : WeightedK4Free k) (v : Fin k) (b : ℝ)
    (hb : ∀ u, W.deg u - 1 / 2 ≤ b) : ZVal W - highT W v ≤ (tVal W - degH W v) * b := by
  rw [← highMass_eq W]
  unfold ZVal highT degH
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  have := mul_le_mul_of_nonneg_left (hb u) (W.w_nonneg u)
  split_ifs <;> linarith

/-- A radius `r < 1/2` satisfying the gap condition of `highT_le`. -/
theorem exists_gap_radius (E : ℝ) (hE : 2 * FVal < E) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ (E / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2 := by
  have hF : 0 < FVal := Scaled.F_pos
  have hE0 : 0 < E := by linarith
  refine ⟨1 / 2 - FVal / (16 * E), ?_, ?_, ?_⟩
  · have : FVal / (16 * E) < 1 / 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  · have : 0 < FVal / (16 * E) := by positivity
    linarith
  · have hq : FVal / (16 * E) < 1 / 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hq0 : 0 < FVal / (16 * E) := by positivity
    have hqE : FVal / (16 * E) * E = FVal / 16 := by field_simp
    set q := FVal / (16 * E)
    have h1 : (E / 2 - FVal) * (1 - 2 * (1 / 2 - q)) = FVal / 16 - 2 * FVal * q := by
      linear_combination hqE
    rw [h1]
    have h2 : 1 / 16 < (1 / 2 - q) ^ 2 := by nlinarith
    nlinarith [mul_pos hF hq0, mul_lt_mul_of_pos_left h2 hF]

theorem root_cap {k : ℕ} (W : WeightedK4Free k) (hF : W.FailsStrict (cExt : ℝ))
    (hl : 1 / 2 < W.lam) (hl1 : W.lam < 1) (he : 2 * FVal < eps W) :
    ∃ b : ℝ, 0 < b ∧ b + (eps W / 2 + FVal / 4) / b ≤ 1 / 2 - GVal W / W.lam ∧
      eps W + GVal W ≤ tVal W * b := by
  have hFp : 0 < FVal := Scaled.F_pos
  have hG := GVal_nonneg W
  have hZ := eps_add_G_eq_Z W
  have ht : 0 < tVal W := by unfold tVal; linarith
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    by_contra h
    rw [not_nonempty_iff] at h
    have := W.w_sum
    simp at this
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image Finset.univ W.deg hne
  have hyb : ∀ u, W.deg u - 1 / 2 ≤ W.deg y - 1 / 2 := fun u => by
    linarith [hy u (Finset.mem_univ u)]
  have hcap := high_excess_le W (W.deg y - 1 / 2) fun u _ => hyb u
  rw [← hZ] at hcap
  have hb : 0 < W.deg y - 1 / 2 := by
    by_contra h
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (not_lt.mp h))]
  refine ⟨W.deg y - 1 / 2, hb, ?_, hcap⟩
  have hdeg := degH_add_degL W y
  have hBl := degL_le_lam W y
  have hmiss := Z_sub_highT_le W y _ hyb
  have hHt := degH_le_t W y
  have hBpos : 0 < degL W y := by unfold tVal at hHt; linarith
  obtain ⟨r, hr, hr2, hgap⟩ := exists_gap_radius (eps W) he
  have hfB : (1 / 2 - degH W y) / degL W y * degL W y = 1 / 2 - degH W y :=
    div_mul_cancel₀ _ hBpos.ne'
  have hT := highT_le W y r ((1 / 2 - degH W y) / degL W y) hF (by linarith) hr hr2 hgap
    (div_nonneg (by unfold tVal at hHt; linarith) hBpos.le)
    ((div_le_one hBpos).mpr (by linarith)) (by rw [hfB]; linarith) (by rw [hfB]; linarith)
  rw [hfB] at hT
  have hfrac : (1 / 2 - degH W y) / degL W y = 1 - (W.deg y - 1 / 2) / degL W y := by
    field_simp
    linarith
  rw [hfrac] at hT
  have hlam : (W.deg y - 1 / 2) / W.lam ≤ (W.deg y - 1 / 2) / degL W y :=
    div_le_div_of_nonneg_left hb.le hBpos hBl
  have hlamG := mul_le_mul_of_nonneg_right hlam hG
  set b := W.deg y - 1 / 2 with hbdef
  have hm : (tVal W - degH W y) * b ≤ (1 / 2 - b) * b :=
    mul_le_mul_of_nonneg_right (by unfold tVal; linarith) hb.le
  have key : eps W / 2 + FVal / 4 ≤ (1 / 2 - GVal W / W.lam - b) * b := by
    have : b / W.lam * GVal W = GVal W / W.lam * b := by ring
    nlinarith
  have := (div_le_iff₀ hb).mpr key
  linarith

end DHK4.Shoulder
