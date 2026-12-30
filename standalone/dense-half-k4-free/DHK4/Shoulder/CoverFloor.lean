module

public import DHK4.Shoulder.RootCap
public import DHK4.Cover.Coords

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- The restriction of the low side to a set. -/
noncomputable def onS (S : Finset (Fin k)) (v : Fin k) : ℝ := if v ∈ S then lo W v else 0

theorem onS_nn (S : Finset (Fin k)) (v : Fin k) : 0 ≤ onS W S v := by
  unfold onS
  split_ifs
  · exact lo_nn W v
  · exact le_rfl

theorem onS_le (S : Finset (Fin k)) (v : Fin k) : onS W S v ≤ lo W v := by
  unfold onS
  split_ifs
  · exact le_rfl
  · exact lo_nn W v

theorem onS_mass {S : Finset (Fin k)} (hS : IsLowCover W S) :
    ∑ v, onS W S v = coverWeight W S := by
  unfold onS coverWeight
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun v hv => ?_
  unfold lo
  rw [ite_eq_left (hS.1 v hv)]

theorem lo_low {v : Fin k} (h : lo W v ≠ 0) : W.deg v < 1 / 2 := by
  by_contra hv
  exact h (by unfold lo; rw [ite_eq_right hv])

/-- Off a cover the low side is independent. -/
theorem rest_ee {S : Finset (Fin k)} (hS : IsLowCover W S) (z : ℝ) :
    ee W.G (fun v => z * (lo W v - onS W S v)) = 0 := by
  rw [ee_smul]
  have h0 : ee W.G (fun v => lo W v - onS W S v) = 0 := by
    unfold ee nb
    have : ∀ v, (lo W v - onS W S v) *
        (∑ u, if W.G.Adj v u then lo W u - onS W S u else 0) = 0 := by
      intro v
      by_cases hv : lo W v - onS W S v = 0
      · rw [hv, zero_mul]
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
        split_ifs with ha
        · by_contra hu
          have key : ∀ y, lo W y - onS W S y ≠ 0 → y ∉ S ∧ W.deg y < 1 / 2 := by
            intro y hy
            have hyS : y ∉ S := fun hm => hy (by unfold onS; rw [ite_eq_left hm, sub_self])
            refine ⟨hyS, lo_low W ?_⟩
            intro h0
            exact hy (by unfold onS; rw [ite_eq_right hyS, h0, sub_zero])
          obtain ⟨h1, h2⟩ := key v hv
          obtain ⟨h3, h4⟩ := key u hu
          rcases hS.2 v u ha h2 h4 with h | h
          · exact h1 h
          · exact h3 h
        · rfl
    rw [Finset.sum_eq_zero fun v _ => this v, mul_zero]
  rw [h0, mul_zero]

/-- A low profile whose complement in `L` is independent pays every low edge. -/
theorem pays (P : Fin k → ℝ) (h0 : ee W.G (fun v => lo W v - P v) = 0) :
    W.uMass = (∑ v, P v * degL W v) - ee W.G P := by
  have h := ee_sub W.G (lo W) P
  rw [h0, lo_edges] at h
  have h2 : ∑ v, P v * nb W.G (lo W) v = ∑ v, P v * degL W v :=
    Finset.sum_congr rfl fun v _ => by rw [lo_nb]
  linarith

theorem onS_low {S : Finset (Fin k)} {v : Fin k} (h : ¬ W.deg v < 1 / 2) : onS W S v = 0 := by
  unfold onS lo
  rw [ite_eq_right h, ite_self]

theorem pays_onS {S : Finset (Fin k)} (hS : IsLowCover W S) :
    W.uMass = (∑ v, onS W S v * degL W v) - ee W.G (onS W S) := by
  refine pays W _ ?_
  have := rest_ee W hS 1
  simpa only [one_mul] using this

theorem tau_two_u : TauGe W (2 * W.uMass) := by
  intro S hS
  have h := pays_onS W hS
  have hn := ee_nonneg W.G (onS_nn W S)
  have hle : ∑ v, onS W S v * degL W v ≤ ∑ v, onS W S v * (1 / 2) := by
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : W.deg v < 1 / 2
    · refine mul_le_mul_of_nonneg_left ?_ (onS_nn W S v)
      have hd : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
      linarith [degH_add_degL W v]
    · rw [onS_low W hv, zero_mul, zero_mul]
  rw [← Finset.sum_mul, onS_mass W hS] at hle
  linarith

theorem missDelta_nn (v : Fin k) : 0 ≤ missDelta W v := by
  unfold missDelta
  linarith [degH_le_t W v]

theorem DVal_eq_low (hl : 1 / 2 < W.lam) : DVal W = ∑ v, lo W v * missDelta W v := by
  rw [(coord W hl).2.2.1]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold lo
  split_ifs
  · rfl
  · rw [zero_mul]

theorem tau_edge (hl : 1 / 2 < W.lam) : TauGe W ((W.uMass - DVal W) / aVal W) := by
  intro S hS
  have ha : 0 < aVal W := by unfold aVal; linarith
  have h := pays_onS W hS
  have hn := ee_nonneg W.G (onS_nn W S)
  have hle : ∑ v, onS W S v * degL W v ≤
      ∑ v, (onS W S v * aVal W + lo W v * missDelta W v) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have hm := missDelta_nn W v
    by_cases hv : W.deg v < 1 / 2
    · have h1 : degL W v ≤ aVal W + missDelta W v := by
        unfold missDelta aVal tVal
        linarith [degH_add_degL W v]
      have h2 := mul_le_mul_of_nonneg_left h1 (onS_nn W S v)
      have h3 := mul_le_mul_of_nonneg_right (onS_le W S v) hm
      linarith
    · rw [onS_low W hv, zero_mul, zero_mul, zero_add]
      exact mul_nonneg (lo_nn W v) hm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, onS_mass W hS, ← DVal_eq_low W hl] at hle
  exact (div_le_iff₀ ha).mpr (by linarith)

/-- On a low half the opposite half is the expensive one. -/
theorem low_half (hF : W.FailsStrict (cExt : ℝ)) (he : 0 ≤ eps W) (X : Fin k → ℝ)
    (h0 : ∀ v, 0 ≤ X v) (h1 : ∀ v, X v ≤ lo W v) (hm : ∑ v, X v = 1 / 2) :
    (cExt : ℝ) < ee W.G (fun v => W.w v - X v) := by
  have hXw : ∀ v, X v ≤ W.w v := fun v => by
    have := split W v
    linarith [h1 v, hi_nn W v]
  obtain ⟨M, hM, hf⟩ := hF
  rcases lt_max_iff.mp (hM.trans_le (hf.profile h0 hXw hm)) with h | h
  · have hs := ee_sub W.G W.w X
    have hd : ∑ v, X v * nb W.G W.w v ≤ ∑ v, X v * (1 / 2) := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : W.deg v < 1 / 2
      · exact mul_le_mul_of_nonneg_left hv.le (h0 v)
      · have h2 := h1 v
        unfold lo at h2
        rw [ite_eq_right hv] at h2
        rw [le_antisymm h2 (h0 v), zero_mul, zero_mul]
    rw [← Finset.sum_mul, hm] at hd
    have hden := W.density_eq
    unfold eps at he
    linarith
  · exact h

/-- `τ ≥ u / WCoord` when `QCoord > 0`. -/
theorem tau_ratio (hF : W.FailsStrict (cExt : ℝ)) (hl : 1 / 2 < W.lam) (he : 0 ≤ eps W)
    (hQ : 0 < QCoord W) (hW : 0 < WCoord W) : TauGe W (W.uMass / WCoord W) := by
  intro S hS
  have ha : 0 < aVal W := by unfold aVal; linarith
  set P := onS W S with hP
  set p := ∑ v, P v with hp
  have hpS : p = coverWeight W S := onS_mass W hS
  have hple : p ≤ W.lam := by
    rw [← lo_sum]; exact Finset.sum_le_sum fun v _ => onS_le W S v
  have hal : aVal W < W.lam := by unfold aVal; linarith
  -- enlarge `P` to mass `q = max p a`
  obtain ⟨z, hz0, hz1, hzq⟩ : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
      p + z * (W.lam - p) = max p (aVal W) := by
    rcases le_total (aVal W) p with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [max_eq_left h]; ring⟩
    · have hd : 0 < W.lam - p := by linarith
      refine ⟨(aVal W - p) / (W.lam - p), div_nonneg (by linarith) hd.le,
        (div_le_one hd).mpr (by linarith), ?_⟩
      rw [max_eq_right h, div_mul_cancel₀ _ hd.ne']
      ring
  set q := max p (aVal W) with hq
  have hqa : aVal W ≤ q := le_max_right _ _
  have hq0 : 0 < q := lt_of_lt_of_le ha hqa
  let P' : Fin k → ℝ := fun v => P v + z * (lo W v - P v)
  have hP'0 : ∀ v, 0 ≤ P' v := fun v =>
    add_nonneg (onS_nn W S v) (mul_nonneg hz0 (sub_nonneg.mpr (onS_le W S v)))
  have hP'1 : ∀ v, P' v ≤ lo W v := fun v => by
    have := mul_le_mul_of_nonneg_right hz1 (sub_nonneg.mpr (onS_le W S v))
    change P v + z * (lo W v - P v) ≤ lo W v
    linarith
  have hP'm : ∑ v, P' v = q := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, lo_sum]
    exact hzq
  have hpay : W.uMass = (∑ v, P' v * degL W v) - ee W.G P' := by
    refine pays W _ ?_
    have h := rest_ee W hS (1 - z)
    rw [← h]
    congr 1
    funext v
    change lo W v - (P v + z * (lo W v - P v)) = _
    ring
  -- the half `H + (a/q) P'`
  set y := aVal W / q with hy
  have hy0 : 0 < y := div_pos ha hq0
  have hy1 : y ≤ 1 := (div_le_one hq0).mpr hqa
  have hyq : y * q = aVal W := div_mul_cancel₀ _ hq0.ne'
  have hcost := low_half W hF he (fun v => lo W v - y * P' v)
    (fun v => by
      have := mul_le_mul_of_nonneg_right hy1 (hP'0 v)
      linarith [hP'1 v])
    (fun v => by linarith [mul_nonneg hy0.le (hP'0 v)])
    (by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hP'm, lo_sum, hyq]
      unfold aVal; ring)
  have hfun : (fun v => W.w v - (lo W v - y * P' v)) = fun v => hi W v + y * P' v := by
    funext v
    linarith [split W v]
  rw [hfun, ee_add, ee_smul, hi_edges, pair_comm] at hcost
  have hcr : ∑ v, y * P' v * nb W.G (hi W) v ≤
      y * (q * (1 / 2) - ∑ v, P' v * degL W v) := by
    rw [← hP'm, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hi_nb, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hy0.le
    by_cases hv : W.deg v < 1 / 2
    · have := mul_le_mul_of_nonneg_left
        (by linarith [degH_add_degL W v] : degH W v ≤ 1 / 2 - degL W v) (hP'0 v)
      linarith
    · have h2 := hP'1 v
      unfold lo at h2
      rw [ite_eq_right hv] at h2
      rw [le_antisymm h2 (hP'0 v)]
      simp
  have hen := ee_nonneg W.G hP'0
  have hyy : y ^ 2 * ee W.G P' ≤ y * ee W.G P' :=
    mul_le_mul_of_nonneg_right (by nlinarith) hen
  have hyu : y * W.uMass < aVal W * WCoord W := by
    have h1 : aVal W * WCoord W = aVal W / 2 + (W.wMass - cExt) := by
      unfold WCoord
      field_simp
    have h2 : y * W.uMass = y * (∑ v, P' v * degL W v) - y * ee W.G P' := by
      rw [hpay]; ring
    have h3 : y * (q * (1 / 2) - ∑ v, P' v * degL W v) =
        aVal W / 2 - y * ∑ v, P' v * degL W v := by
      rw [← hyq]; ring
    linarith
  have hu := (coord W hl).1
  rw [← hpS]
  refine (div_le_iff₀ hW).mpr ?_
  rcases le_total (aVal W) p with h | h
  · have hqp : q = p := max_eq_left h
    have h4 := mul_lt_mul_of_pos_left hyu hq0
    have h5 : q * (y * W.uMass) = aVal W * W.uMass := by rw [← hyq]; ring
    have h6 : aVal W * W.uMass < aVal W * (p * WCoord W) := by
      rw [← h5, ← hqp]; linarith
    exact (lt_of_mul_lt_mul_left h6 ha.le).le
  · exfalso
    have hqp : q = aVal W := max_eq_right h
    have : y = 1 := by rw [hy, hqp, div_self ha.ne']
    rw [this] at hyu
    linarith

end DHK4.Shoulder
