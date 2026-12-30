module

public import DHK4.Shoulder.IndFloor
public import DHK4.Shoulder.SignPoint

/-! Low halves, the degree inside a high neighbourhood, and the missed-mass floor. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- Every low half `X` satisfies `C < e(X) + ∫_X g`. -/
theorem low_half_cost (hF : W.FailsStrict (cExt : ℝ)) (he : 0 ≤ eps W) (X : Fin k → ℝ)
    (h0 : ∀ v, 0 ≤ X v) (h1 : ∀ v, X v ≤ lo W v) (hm : ∑ v, X v = 1 / 2) :
    CVal W < ee W.G X + ∑ v, X v * (1 / 2 - W.deg v) := by
  have h := low_half W hF he X h0 h1 hm
  have hs := ee_sub W.G W.w X
  have hd : ∑ v, X v * (1 / 2 - W.deg v) = (∑ v, X v) * (1 / 2) - ∑ v, X v * nb W.G W.w v := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [← W.deg_eq]; ring
  have hden := W.density_eq
  rw [hd, hm]
  unfold CVal eps
  linarith

theorem lo_gap_sum : ∑ v, lo W v * (1 / 2 - W.deg v) = GVal W := by
  unfold lo GVal
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : W.deg v < 1 / 2
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- A low profile `P` with independent complement data: the scaled remainder `lo - I`. -/
theorem remainder_cost (hF : W.FailsStrict (cExt : ℝ)) (he : 0 ≤ eps W) (I : Fin k → ℝ)
    (h0 : ∀ v, 0 ≤ I v) (h1 : ∀ v, I v ≤ lo W v) (hI : ee W.G I = 0)
    (hi : ∑ v, I v ≤ aVal W) :
    4 * CVal W * (W.lam - ∑ v, I v) ^ 2 + ∑ v, I v * degL W v ≤
      W.uMass + 2 * (W.lam - ∑ v, I v) * GVal W := by
  set i := ∑ v, I v with hidef
  have hb : 1 / 2 ≤ W.lam - i := by unfold aVal at hi; linarith
  set b := W.lam - i with hbdef
  have hb0 : 0 < 2 * b := by linarith
  have hz0 : 0 ≤ 1 / (2 * b) := by positivity
  have hz1 : 1 / (2 * b) ≤ 1 := (div_le_one hb0).mpr (by linarith)
  have hR : ∀ v, 0 ≤ lo W v - I v := fun v => sub_nonneg.mpr (h1 v)
  have h := low_half_cost W hF he (fun v => 1 / (2 * b) * (lo W v - I v))
    (fun v => mul_nonneg hz0 (hR v))
    (fun v => (mul_le_of_le_one_left (hR v) hz1).trans (by linarith [h0 v]))
    (by rw [← Finset.mul_sum, Finset.sum_sub_distrib, lo_sum]; field_simp; exact hbdef.symm)
  have hc : ee W.G (fun v => lo W v - I v) = W.uMass - ∑ v, I v * degL W v := by
    rw [ee_sub, lo_edges, hI]
    simp_rw [lo_nb]
    ring
  have hg : ∑ v, 1 / (2 * b) * (lo W v - I v) * (1 / 2 - W.deg v) ≤ 1 / (2 * b) * GVal W := by
    rw [← lo_gap_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hz0
    by_cases hv : W.deg v < 1 / 2
    · exact mul_le_mul_of_nonneg_right (by linarith [h0 v]) (by linarith)
    · have h2 := h1 v
      unfold lo at h2 ⊢
      rw [ite_eq_right hv] at h2 ⊢
      rw [le_antisymm h2 (h0 v), sub_zero]
  rw [ee_smul, hc] at h
  have h3 := h.trans_le (add_le_add_right hg _)
  have h4 := mul_lt_mul_of_pos_left h3 (by positivity : 0 < (2 * b) ^ 2)
  have e1 : (2 * b) ^ 2 * ((1 / (2 * b)) ^ 2 * (W.uMass - ∑ v, I v * degL W v) +
      1 / (2 * b) * GVal W) = W.uMass - ∑ v, I v * degL W v + 2 * b * GVal W := by
    field_simp
  rw [e1] at h4
  linarith

/-- `ξ ≥ 0`. -/
theorem xi_nonneg (hF : W.FailsStrict (cExt : ℝ)) (he : 0 ≤ eps W) (hl : 1 / 2 < W.lam) :
    4 * CVal W * W.lam ^ 2 ≤ W.uMass + 2 * W.lam * GVal W := by
  have h := remainder_cost W hF he (fun _ => 0) (fun _ => le_rfl) (lo_nn W)
    (by unfold ee; simp) (by simp; unfold aVal; linarith)
  simpa using h

/-- The floor for `τ` that also works when `QCoord ≤ 0`. -/
theorem tau_neg (hF : W.FailsStrict (cExt : ℝ)) (he : 0 ≤ eps W)
    (hC : 0 < CVal W) (hCG : CVal W ≤ GVal W) :
    TauGe W (W.lam - GVal W / (2 * CVal W)) := by
  intro S hS
  have hm := onS_mass W hS
  have hq : 1 / 2 ≤ GVal W / (2 * CVal W) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  rcases le_or_gt (W.lam - coverWeight W S) (1 / 2) with h | h
  · linarith
  set i := W.lam - coverWeight W S with hi
  have hi0 : 0 < 2 * i := by linarith
  have hz0 : 0 ≤ 1 / (2 * i) := by positivity
  have hz1 : 1 / (2 * i) ≤ 1 := (div_le_one hi0).mpr (by linarith)
  have hR : ∀ v, 0 ≤ lo W v - onS W S v := fun v => sub_nonneg.mpr (onS_le W S v)
  have hX1 : ∀ v, 1 / (2 * i) * (lo W v - onS W S v) ≤ 1 / (2 * i) * lo W v := fun v =>
    mul_le_mul_of_nonneg_left (by linarith [onS_nn W S v]) hz0
  have h2 := low_half_cost W hF he (fun v => 1 / (2 * i) * (lo W v - onS W S v))
    (fun v => mul_nonneg hz0 (hR v))
    (fun v => (hX1 v).trans (mul_le_of_le_one_left (lo_nn W v) hz1))
    (by rw [← Finset.mul_sum, Finset.sum_sub_distrib, lo_sum, hm, ← hi]; field_simp)
  rw [rest_ee W hS, zero_add] at h2
  have h3 : ∑ v, 1 / (2 * i) * (lo W v - onS W S v) * (1 / 2 - W.deg v) ≤
      1 / (2 * i) * GVal W := by
    rw [← lo_gap_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : W.deg v < 1 / 2
    · have := mul_le_mul_of_nonneg_right (hX1 v) (by linarith : 0 ≤ 1 / 2 - W.deg v)
      linarith
    · have h0 : lo W v = 0 := by unfold lo; rw [ite_eq_right hv]
      rw [h0, onS_low W hv]; simp
  have h4 := h2.trans_le h3
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ hi0] at h4
  have h5 : i < GVal W / (2 * CVal W) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  linarith

/-- Low neighbours of `y`, as a profile. -/
noncomputable def nbL (y v : Fin k) : ℝ := if W.G.Adj y v then lo W v else 0

theorem nbL_nn (y v : Fin k) : 0 ≤ nbL W y v := by
  unfold nbL
  split_ifs
  · exact lo_nn W v
  · exact le_rfl

theorem nbL_le (y v : Fin k) : nbL W y v ≤ lo W v := by
  unfold nbL
  split_ifs
  · exact le_rfl
  · exact lo_nn W v

theorem nbL_mass (y : Fin k) : ∑ v, nbL W y v = degL W y := by
  rw [← lo_nb]; rfl

/-- Inside `N(y)` no low degree exceeds the largest independent low mass. -/
theorem inner_deg {τ : ℝ} (hτ : TauGe W τ) (y u : Fin k) (hyu : W.G.Adj y u) :
    nb W.G (nbL W y) u ≤ W.lam - τ := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun x =>
    W.deg x < 1 / 2 ∧ ¬ (W.G.Adj y x ∧ W.G.Adj u x)
  have hS : IsLowCover W S := by
    refine ⟨fun x hx => (Finset.mem_filter.mp hx).2.1, fun x z hxz hx hz => ?_⟩
    by_contra h
    rw [not_or] at h
    have hx' : W.G.Adj y x ∧ W.G.Adj u x := by
      by_contra q
      exact h.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, q⟩)
    have hz' : W.G.Adj y z ∧ W.G.Adj u z := by
      by_contra q
      exact h.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, q⟩)
    exact W.no_k4 hyu hx'.1 hz'.1 hx'.2 hz'.2 hxz
  have h := hτ S hS
  rw [← onS_mass W hS] at h
  have hsum : ∑ v, onS W S v + nb W.G (nbL W y) u = W.lam := by
    rw [← lo_sum]
    unfold nb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold onS nbL
    by_cases hv : W.deg v < 1 / 2
    · by_cases hy : W.G.Adj y v <;> by_cases hu : W.G.Adj u v <;>
        simp only [S, Finset.mem_filter, Finset.mem_univ, hy, hu, hv, and_true, and_false,
          not_true_eq_false, not_false_eq_true, ite_true, ite_false, add_zero, zero_add]
    · have h0 : lo W v = 0 := by unfold lo; rw [ite_eq_right hv]
      rw [h0]; simp
  linarith

/-- Edges of `L` not inside `N(y)` cost at most half the missed mass. -/
theorem inner_edges (y : Fin k) :
    2 * W.uMass - missM W y ≤ ∑ v, nbL W y v * nb W.G (nbL W y) v := by
  let R : Fin k → ℝ := fun v => lo W v - nbL W y v
  have hR0 : ∀ v, 0 ≤ R v := fun v => sub_nonneg.mpr (nbL_le W y v)
  have hfun : (fun v => R v + nbL W y v) = lo W := by funext v; change _ - _ + _ = _; ring
  have h1 := ee_add W.G R (nbL W y)
  rw [hfun, lo_edges] at h1
  have h2 : ∑ v, R v * degL W v = 2 * ee W.G R + ∑ v, R v * nb W.G (nbL W y) v := by
    have : ∀ v, degL W v = nb W.G R v + nb W.G (nbL W y) v := fun v => by
      rw [← nb_add, hfun, lo_nb]
    simp_rw [this, mul_add, Finset.sum_add_distrib]
    unfold ee; ring
  have h3 : ∑ v, R v * degL W v ≤ ∑ v, R v * (1 / 2) := by
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : W.deg v < 1 / 2
    · refine mul_le_mul_of_nonneg_left ?_ (hR0 v)
      have : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
      linarith [degH_add_degL W v]
    · have h0 : lo W v = 0 := by unfold lo; rw [ite_eq_right hv]
      have h4 := nbL_le W y v
      have h5 := nbL_nn W y v
      have : R v = 0 := by change lo W v - nbL W y v = 0; linarith
      rw [this, zero_mul, zero_mul]
  have h4 : ∑ v, R v * (1 / 2) = missM W y / 2 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, lo_sum, nbL_mass]
    unfold missM; ring
  have h5 := ee_nonneg W.G hR0
  have h6 : ∑ v, nbL W y v * nb W.G (nbL W y) v = 2 * ee W.G (nbL W y) := by unfold ee; ring
  rw [h6]
  linarith

/-- Averaging an affine bound for the degree integral over the neighbourhoods inside `J`. -/
theorem inner_average (y : Fin k) (V π r : ℝ) (hπr : π ≤ r) (hr : 0 < r)
    (hrV : V + π * r ≤ r ^ 2)
    (haff : ∀ u, W.G.Adj y u → W.deg u < 1 / 2 →
      nb W.G (fun z => nbL W y z * degL W z) u ≤ V + π * nb W.G (nbL W y) u) :
    ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ r * degL W y := by
  set J := nbL W y with hJ
  set E := ∑ v, J v * nb W.G J v with hE
  have hJ0 : ∀ v, 0 ≤ J v := nbL_nn W y
  have hB0 : 0 ≤ degL W y := by rw [← nbL_mass]; exact Finset.sum_nonneg fun v _ => hJ0 v
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun v _ => mul_nonneg (hJ0 v) (nb_nonneg W.G hJ0 v)
  have hcs := cauchy hJ0 (nb W.G J)
  rw [nbL_mass] at hcs
  have h1 : ∑ v, J v * nb W.G J v ^ 2 ≤ ∑ v, (J v * degL W v) * nb W.G J v := by
    refine Finset.sum_le_sum fun v _ => ?_
    have h2 : nb W.G J v ≤ degL W v := by rw [← lo_nb]; exact nb_mono W.G (nbL_le W y) v
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hJ0 v) (nb_nonneg W.G hJ0 v))
    linarith
  have h2 := pair_comm W.G (fun v => J v * degL W v) J
  have h3 : ∑ v, J v * nb W.G (fun z => J z * degL W z) v ≤ V * degL W y + π * E := by
    rw [← nbL_mass, Finset.mul_sum, hE, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : W.G.Adj y u ∧ W.deg u < 1 / 2
    · have := mul_le_mul_of_nonneg_left (haff u hu.1 hu.2) (hJ0 u)
      linarith
    · have : J u = 0 := by
        change nbL W y u = 0
        unfold nbL lo
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hu
        · rfl
        · rfl
      rw [show nbL W y u = 0 from this, this]; simp
  have h4 : E ^ 2 ≤ degL W y * (V * degL W y + π * E) :=
    hcs.trans (mul_le_mul_of_nonneg_left (by linarith) hB0)
  by_contra hcon
  have hlt : r * degL W y < E := not_le.mp hcon
  have h5 := mul_pos (sub_pos.mpr hlt) (by
    have := mul_nonneg (sub_nonneg.mpr hπr) hB0
    have := mul_nonneg hr.le hB0
    linarith : 0 < E + (r - π) * degL W y)
  have h6 := mul_nonneg (sub_nonneg.mpr hrV) (mul_nonneg hB0 hB0)
  linarith

/-- The missed-mass floor. -/
theorem miss_floor (y : Fin k) (r : ℝ) (hr1 : r < 1)
    (h : ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ r * degL W y) :
    (2 * W.uMass - r * W.lam) / (1 - r) ≤ missM W y := by
  have h1 := inner_edges W y
  have h2 : degL W y = W.lam - missM W y := by unfold missM; ring
  rw [h2] at h
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem inner_max {τ : ℝ} (hτ : TauGe W τ) (y : Fin k) :
    ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ (W.lam - τ) * degL W y := by
  rw [← nbL_mass, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases ha : W.G.Adj y v
  · have := mul_le_mul_of_nonneg_left (inner_deg W hτ y v ha) (nbL_nn W y v)
    linarith
  · have : nbL W y v = 0 := by unfold nbL; rw [ite_eq_right ha]
    rw [this, zero_mul, mul_zero]

end DHK4.Shoulder
