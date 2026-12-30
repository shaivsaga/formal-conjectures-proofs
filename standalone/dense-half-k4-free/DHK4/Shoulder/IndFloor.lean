module

public import DHK4.Shoulder.CoverFloor

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- If `P` has mean degree `density`, its two scaled halves cost the same, so `P` is expensive. -/
theorem balanced_cost (hF : W.FailsStrict (cExt : ℝ)) (P : Fin k → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u) (hm : ∑ u, P u = κ)
    (hd : ∑ u, P u * W.deg u = (1 / 2 + eps W) * κ) :
    4 * (cExt : ℝ) * κ ^ 2 ≤ ee W.G P ∨
      4 * (cExt : ℝ) * κ ^ 2 - (eps W / 2 - FVal) * (1 - 2 * κ) ≤ ee W.G P := by
  have hden : W.density = 1 / 2 + eps W := by unfold eps; ring
  rcases le_or_gt κ (1 / 2) with h | h
  · right
    have ha := Scaled.alternative W P hF hP (by rw [hm]; exact h)
    rw [hm, hd, hden] at ha
    unfold FVal
    rcases ha with ha | ha <;> linarith
  · left
    have h2 : 0 < 2 * κ := by linarith
    let X : Fin k → ℝ := fun u => 1 / (2 * κ) * P u
    have hz0 : 0 ≤ 1 / (2 * κ) := by positivity
    have hz1 : 1 / (2 * κ) ≤ 1 := (div_le_one h2).mpr (by linarith)
    have hX0 : ∀ u, 0 ≤ X u := fun u => mul_nonneg hz0 (hP u).1
    have hX1 : ∀ u, X u ≤ W.w u := fun u =>
      (mul_le_of_le_one_left (hP u).1 hz1).trans (hP u).2
    have hXm : ∑ u, X u = 1 / 2 := by
      change ∑ u, 1 / (2 * κ) * P u = 1 / 2
      rw [← Finset.mul_sum, hm]
      field_simp
    obtain ⟨M, hM, hf⟩ := hF
    have hc := hM.trans_le (hf.profile hX0 hX1 hXm)
    have hXd : ∑ u, X u * nb W.G W.w u = W.density / 2 := by
      have : ∑ u, X u * nb W.G W.w u = 1 / (2 * κ) * ∑ u, P u * W.deg u := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [← W.deg_eq]; ring
      rw [this, hd, hden]
      field_simp
    have hcomp : ee W.G (fun u => W.w u - X u) = ee W.G X := by
      have hs := ee_sub W.G W.w X
      rw [hXd] at hs
      have := W.density_eq
      linarith
    rw [hcomp, max_self] at hc
    have hXe : ee W.G X = (1 / (2 * κ)) ^ 2 * ee W.G P := ee_smul W.G _ P
    rw [hXe] at hc
    have h4 := mul_lt_mul_of_pos_left hc (by positivity : 0 < (2 * κ) ^ 2)
    have h5 : (2 * κ) ^ 2 * ((1 / (2 * κ)) ^ 2 * ee W.G P) = ee W.G P := by
      field_simp
    rw [h5] at h4
    linarith

/-- An independent low set of mass `i` is impossible, so the cover number is at least
`lam - i`. -/
theorem ind_floor (hF : W.FailsStrict (cExt : ℝ)) (he : 0 < eps W) (hl1 : W.lam < 1)
    (i : ℝ) (hi0 : 0 < i) (hil : i < W.lam)
    (hex : ∀ ρ : ℝ, 0 ≤ ρ → eps W * i ≤ ρ * (eps W * W.lam + GVal W) →
      ρ * (eps W * W.lam + GVal W) ≤ eps W * i + GVal W →
      ρ * tVal W * i + ρ ^ 2 * W.wMass < 4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 ∧
      ρ * tVal W * i + ρ ^ 2 * W.wMass < 4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 -
        (eps W / 2 - FVal) * (1 - 2 * (i + ρ * tVal W))) :
    TauGe W (W.lam - i) := by
  intro S hS
  by_contra hcon
  have hcon' : coverWeight W S < W.lam - i := not_le.mp hcon
  have ht : 0 < tVal W := by unfold tVal; linarith
  have hG := GVal_nonneg W
  have hSm := onS_mass W hS
  set r := W.lam - coverWeight W S with hr
  have hri : i < r := by linarith
  have hr0 : 0 < r := by linarith
  set z := i / r with hz
  have hz0 : 0 ≤ z := div_nonneg hi0.le hr0.le
  have hz1 : z ≤ 1 := (div_le_one hr0).mpr hri.le
  let I : Fin k → ℝ := fun v => z * (lo W v - onS W S v)
  have hR0 : ∀ v, 0 ≤ lo W v - onS W S v := fun v => sub_nonneg.mpr (onS_le W S v)
  have hI0 : ∀ v, 0 ≤ I v := fun v => mul_nonneg hz0 (hR0 v)
  have hI1 : ∀ v, I v ≤ lo W v := fun v =>
    (mul_le_of_le_one_left (hR0 v) hz1).trans (by linarith [onS_nn W S v])
  have hIe : ee W.G I = 0 := rest_ee W hS z
  have hIm : ∑ v, I v = i := by
    change ∑ v, z * (lo W v - onS W S v) = i
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, lo_sum, hSm]
    exact div_mul_cancel₀ _ hr0.ne'
  have hIlow : ∀ v, ¬ W.deg v < 1 / 2 → I v = 0 := fun v hv => by
    have h := hI1 v
    unfold lo at h
    rw [ite_eq_right hv] at h
    exact le_antisymm h (hI0 v)
  set g := ∑ v, I v * (1 / 2 - W.deg v) with hg
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun v _ => by
    by_cases hv : W.deg v < 1 / 2
    · exact mul_nonneg (hI0 v) (by linarith)
    · rw [hIlow v hv, zero_mul]
  have hgG : g ≤ GVal W := by
    unfold GVal
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : W.deg v < 1 / 2
    · rw [ite_eq_left hv]
      have h := hI1 v
      unfold lo at h
      rw [ite_eq_left hv] at h
      exact mul_le_mul_of_nonneg_right h (by linarith)
    · rw [ite_eq_right hv, hIlow v hv, zero_mul]
  have hE : 0 < eps W * W.lam + GVal W := by
    have := mul_pos he (hi0.trans hil)
    linarith
  set ρ := (eps W * i + g) / (eps W * W.lam + GVal W) with hρ
  have hρe : ρ * (eps W * W.lam + GVal W) = eps W * i + g := div_mul_cancel₀ _ hE.ne'
  have hρ0 : 0 ≤ ρ := div_nonneg (add_nonneg (mul_nonneg he.le hi0.le) hg0) hE.le
  have hρ1 : ρ ≤ 1 := (div_le_one hE).mpr
    (add_le_add (mul_le_mul_of_nonneg_left hil.le he.le) hgG)
  obtain ⟨h1, h2⟩ := hex ρ hρ0 (by rw [hρe]; linarith) (by rw [hρe]; linarith)
  let P : Fin k → ℝ := fun v => I v + ρ * hi W v
  have hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u := fun u => by
    have h3 := hi_nn W u
    refine ⟨add_nonneg (hI0 u) (mul_nonneg hρ0 h3), ?_⟩
    have h4 := mul_le_of_le_one_left h3 hρ1
    have h5 := split W u
    change I u + ρ * hi W u ≤ W.w u
    linarith [hI1 u]
  have hPm : ∑ u, P u = i + ρ * tVal W := by
    change ∑ u, (I u + ρ * hi W u) = _
    rw [Finset.sum_add_distrib, hIm, ← Finset.mul_sum, hi_sum]
  have hId : ∑ u, I u * W.deg u = i / 2 - g := by
    rw [hg, ← hIm, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hHd : ∑ u, hi W u * W.deg u = tVal W / 2 + (eps W + GVal W) := by
    rw [eps_add_G_eq_Z, ← hi_sum W, Finset.sum_div]
    unfold ZVal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold hi
    by_cases hu : W.deg u < 1 / 2
    · rw [ite_eq_left hu, ite_eq_right (not_not_intro hu)]; ring
    · rw [ite_eq_right hu, ite_eq_left hu]; ring
  have hPd : ∑ u, P u * W.deg u = (1 / 2 + eps W) * (i + ρ * tVal W) := by
    have : ∑ u, P u * W.deg u = (∑ u, I u * W.deg u) + ρ * ∑ u, hi W u * W.deg u := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by change (I u + ρ * hi W u) * _ = _; ring
    rw [this, hId, hHd]
    unfold tVal
    linear_combination hρe
  have hPe : ee W.G P ≤ ρ * tVal W * i + ρ ^ 2 * W.wMass := by
    have h3 := ee_add W.G I (fun u => ρ * hi W u)
    have h4 : ∑ v, I v * nb W.G (fun u => ρ * hi W u) v ≤ ρ * tVal W * i := by
      rw [← hIm, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [nb_smul, hi_nb]
      have := mul_le_mul_of_nonneg_left (degH_le_t W v) (mul_nonneg (hI0 v) hρ0)
      linarith
    rw [hIe, ee_smul, hi_edges] at h3
    change ee W.G (fun u => I u + ρ * hi W u) ≤ _
    linarith
  rcases balanced_cost W hF P _ (by have := mul_nonneg hρ0 ht.le; linarith) hP hPm hPd with h | h
  · linarith
  · linarith

end DHK4.Shoulder
