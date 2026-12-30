module

public import DHK4.Shoulder.Saving

/-! The cover number of the low neighbourhood of a high vertex (paper (19), (20)). -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- A low profile of mass at least `a` pays at most `W` per unit of mass. -/
theorem prof_ratio (hF : W.FailsStrict (cExt : ℝ)) (hl : 1 / 2 < W.lam) (he : 0 ≤ eps W)
    (P : Fin k → ℝ) (h0 : ∀ v, 0 ≤ P v) (h1 : ∀ v, P v ≤ lo W v) (hm : aVal W ≤ ∑ v, P v) :
    (∑ v, P v * degL W v) - ee W.G P ≤ (∑ v, P v) * WCoord W := by
  have ha : 0 < aVal W := by unfold aVal; linarith
  set q := ∑ v, P v with hq
  have hq0 : 0 < q := lt_of_lt_of_le ha hm
  set y := aVal W / q with hy
  have hy0 : 0 < y := div_pos ha hq0
  have hy1 : y ≤ 1 := (div_le_one hq0).mpr hm
  have hyq : y * q = aVal W := div_mul_cancel₀ _ hq0.ne'
  have hcost := low_half W hF he (fun v => lo W v - y * P v)
    (fun v => by
      have := mul_le_mul_of_nonneg_right hy1 (h0 v)
      linarith [h1 v])
    (fun v => by linarith [mul_nonneg hy0.le (h0 v)])
    (by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hq, lo_sum, hyq]
      unfold aVal; ring)
  have hfun : (fun v => W.w v - (lo W v - y * P v)) = fun v => hi W v + y * P v := by
    funext v
    linarith [split W v]
  rw [hfun, ee_add, ee_smul, hi_edges, pair_comm] at hcost
  have hcr : ∑ v, y * P v * nb W.G (hi W) v ≤ y * (q * (1 / 2) - ∑ v, P v * degL W v) := by
    rw [hq, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [hi_nb, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hy0.le
    by_cases hv : W.deg v < 1 / 2
    · have := mul_le_mul_of_nonneg_left
        (by linarith [degH_add_degL W v] : degH W v ≤ 1 / 2 - degL W v) (h0 v)
      linarith
    · have h2 := h1 v
      unfold lo at h2
      rw [ite_eq_right hv] at h2
      rw [le_antisymm h2 (h0 v)]
      simp
  have hen := ee_nonneg W.G h0
  have hyy : y ^ 2 * ee W.G P ≤ y * ee W.G P :=
    mul_le_mul_of_nonneg_right (by nlinarith) hen
  have h2 : aVal W * WCoord W = aVal W / 2 + (W.wMass - cExt) := by
    unfold WCoord
    field_simp
  have h3 : y * (q * (1 / 2)) = aVal W / 2 := by rw [← hyq]; ring
  have h4 : y * ((∑ v, P v * degL W v) - ee W.G P) ≤ y * (q * WCoord W) := by
    have : y * (q * WCoord W) = aVal W * WCoord W := by rw [← hyq]; ring
    rw [this]
    linarith
  exact le_of_mul_le_mul_left h4 hy0

theorem nbL_eq_lo {v u : Fin k} (h : W.G.Adj v u) : nbL W v u = lo W u := by
  unfold nbL; rw [ite_eq_left h]

theorem nbL_eq_zero {v u : Fin k} (h : ¬ W.G.Adj v u) : nbL W v u = 0 := by
  unfold nbL; rw [ite_eq_right h]

theorem nbL_low {v u : Fin k} (h : nbL W v u ≠ 0) : W.deg u < 1 / 2 :=
  lo_low W (by rw [← nbL_eq_lo W (nbL_supp W h)]; exact h)

/-- What we use about the inner cover number `σ` of `J = N(v) ∩ L`. -/
structure InnerCov (v : Fin k) (σ : ℝ) : Prop where
  nn : 0 ≤ σ
  miss : ∀ a, nbH W v a ≠ 0 → σ ≤ degL W v - nb W.G (nbL W v) a
  half : ee W.G (nbL W v) ≤ σ / 2
  tau : ∀ τ, TauGe W τ → τ - missM W v ≤ σ
  hiC : W.FailsStrict (cExt : ℝ) → 1 / 2 < W.lam → 0 ≤ eps W → aVal W ≤ σ →
    ee W.G (nbL W v) ≤ σ * WCoord W
  loC : W.FailsStrict (cExt : ℝ) → 1 / 2 < W.lam → 0 ≤ eps W → σ ≤ aVal W →
    0 < missM W v - aVal W + σ →
    QCoord W * missM W v ≤ (missM W v - aVal W + σ) * (W.uMass - ee W.G (nbL W v))

theorem exists_inner_cov (v : Fin k) : ∃ σ, InnerCov W v σ := by
  classical
  set J := nbL W v with hJ
  have hJ0 : ∀ u, 0 ≤ J u := nbL_nn W v
  have hJ1 : ∀ u, J u ≤ lo W u := nbL_le W v
  let Cov : Finset (Fin k) → Prop := fun S =>
    ∀ x z, W.G.Adj x z → J x ≠ 0 → J z ≠ 0 → x ∈ S ∨ z ∈ S
  let mass : Finset (Fin k) → ℝ := fun S => ∑ u, if u ∈ S then J u else 0
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (Finset.univ.filter Cov) mass
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x _ _ _ _ => Or.inl (Finset.mem_univ x)⟩⟩
  have hSC : Cov S := (Finset.mem_filter.mp hS).2
  have hmin' : ∀ S', Cov S' → mass S ≤ mass S' := fun S' h =>
    hmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  let P : Fin k → ℝ := fun u => if u ∈ S then J u else 0
  have hP0 : ∀ u, 0 ≤ P u := fun u => by
    change 0 ≤ if u ∈ S then J u else 0
    split_ifs
    · exact hJ0 u
    · exact le_rfl
  have hPJ : ∀ u, P u ≤ J u := fun u => by
    change (if u ∈ S then J u else 0) ≤ J u
    split_ifs
    · exact le_rfl
    · exact hJ0 u
  have hPm : ∑ u, P u = mass S := rfl
  have hind : ee W.G (fun u => J u - P u) = 0 := by
    unfold ee nb
    have : ∀ x, (J x - P x) * (∑ z, if W.G.Adj x z then J z - P z else 0) = 0 := by
      intro x
      by_cases hx : J x - P x = 0
      · rw [hx, zero_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ?_)
      split_ifs with ha
      · by_contra hz
        have key : ∀ y, J y - P y ≠ 0 → y ∉ S ∧ J y ≠ 0 := by
          intro y hy
          have hyS : y ∉ S := fun hmem => hy (by
            change J y - (if y ∈ S then J y else 0) = 0
            rw [ite_eq_left hmem, sub_self])
          refine ⟨hyS, fun h0 => hy ?_⟩
          change J y - (if y ∈ S then J y else 0) = 0
          rw [ite_eq_right hyS, h0, sub_zero]
        obtain ⟨h1, h2⟩ := key x hx
        obtain ⟨h3, h4⟩ := key z hz
        rcases hSC x z ha h2 h4 with h | h
        · exact h1 h
        · exact h3 h
      · rfl
    rw [Finset.sum_eq_zero fun x _ => this x, mul_zero]
  have hpay : ee W.G J = (∑ u, P u * nb W.G J u) - ee W.G P := by
    have h := ee_sub W.G J P
    rw [hind] at h
    linarith
  have heP := ee_nonneg W.G hP0
  have hnbJ : ∀ u, nb W.G J u ≤ degL W u := fun u => by
    rw [← lo_nb]; exact nb_mono W.G hJ1 u
  have hPlow : ∀ u, ¬ W.deg u < 1 / 2 → P u = 0 := fun u hu => by
    have h2 := (hPJ u).trans (hJ1 u)
    unfold lo at h2
    rw [ite_eq_right hu] at h2
    exact le_antisymm h2 (hP0 u)
  have hJm : ∑ u, J u = degL W v := nbL_mass W v
  have hMm : ∑ u, (lo W u - J u) = missM W v := by
    rw [Finset.sum_sub_distrib, lo_sum, hJm]; rfl
  have hPdeg : ∑ u, P u * nb W.G J u ≤ ∑ u, P u * degL W u :=
    Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hnbJ u) (hP0 u)
  refine ⟨mass S, Finset.sum_nonneg fun u _ => hP0 u, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hva := (nbH_supp W ha).1
    have h1 := hmin' (Finset.univ.filter fun u => ¬ W.G.Adj a u) (by
      intro x z hxz hx hz
      by_contra h
      rw [not_or] at h
      have h2 : W.G.Adj a x := by
        by_contra q; exact h.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q⟩)
      have h3 : W.G.Adj a z := by
        by_contra q; exact h.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q⟩)
      exact W.no_k4 hva (nbL_supp W hx) (nbL_supp W hz) h2 h3 hxz)
    refine h1.trans_eq ?_
    rw [← hJm]
    unfold nb
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h2 : W.G.Adj a u
    · have h3 : u ∉ Finset.univ.filter fun u => ¬ W.G.Adj a u := fun q =>
        (Finset.mem_filter.mp q).2 h2
      rw [ite_eq_right h3, ite_eq_left h2, sub_self]
    · have h3 : u ∈ Finset.univ.filter fun u => ¬ W.G.Adj a u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      rw [ite_eq_left h3, ite_eq_right h2, sub_zero]
  · have : ∑ u, P u * nb W.G J u ≤ ∑ u, P u * (1 / 2) := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : W.deg u < 1 / 2
      · refine mul_le_mul_of_nonneg_left ?_ (hP0 u)
        have hd : 0 ≤ degH W u := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) u
        linarith [degH_add_degL W u, hnbJ u]
      · rw [hPlow u hu, zero_mul, zero_mul]
    rw [← Finset.sum_mul, hPm] at this
    linarith
  · intro τ hτ
    let S' : Finset (Fin k) := Finset.univ.filter fun u =>
      W.deg u < 1 / 2 ∧ (u ∈ S ∨ J u = 0)
    have hcov : IsLowCover W S' := by
      refine ⟨fun x hx => (Finset.mem_filter.mp hx).2.1, fun x z hxz hx hz => ?_⟩
      by_cases h1 : J x = 0
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, Or.inr h1⟩)
      by_cases h2 : J z = 0
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, Or.inr h2⟩)
      rcases hSC x z hxz h1 h2 with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, Or.inl h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, Or.inl h⟩)
    have h1 := hτ S' hcov
    rw [← onS_mass W hcov] at h1
    have h2 : ∑ u, onS W S' u ≤ ∑ u, (P u + (lo W u - J u)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      unfold onS
      split_ifs with hu
      · rcases (Finset.mem_filter.mp hu).2.2 with h | h
        · have : P u = J u := by
            change (if u ∈ S then J u else 0) = J u
            rw [ite_eq_left h]
          linarith
        · linarith [hP0 u]
      · linarith [hP0 u, hJ1 u]
    rw [Finset.sum_add_distrib, hMm, hPm] at h2
    linarith
  · intro hF hl he hσ
    have h1 := prof_ratio W hF hl he P hP0 (fun u => (hPJ u).trans (hJ1 u)) hσ
    rw [hPm] at h1
    linarith
  · intro hF hl he hσ hz
    set M := missM W v with hM
    have hM0 : 0 < M := by linarith
    set l := (aVal W - mass S) / M with hl'
    have hlM : l * M = aVal W - mass S := div_mul_cancel₀ _ hM0.ne'
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hM0.le
    have hl1 : l ≤ 1 := (div_le_one hM0).mpr (by linarith)
    have hR0 : ∀ u, 0 ≤ lo W u - J u := fun u => sub_nonneg.mpr (hJ1 u)
    have h1 := prof_ratio W hF hl he (fun u => P u + l * (lo W u - J u))
      (fun u => add_nonneg (hP0 u) (mul_nonneg hl0 (hR0 u)))
      (fun u => by
        have := mul_le_mul_of_nonneg_right hl1 (hR0 u)
        linarith [hPJ u])
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hMm, hlM, hPm]; linarith)
    have hmass : ∑ u, (P u + l * (lo W u - J u)) = aVal W := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hMm, hlM, hPm]; ring
    rw [hmass] at h1
    have h2 := ee_sub W.G (lo W) (fun u => P u + l * (lo W u - J u))
    simp_rw [lo_nb] at h2
    rw [lo_edges] at h2
    have e1 : (fun u => lo W u - (P u + l * (lo W u - J u))) =
        fun u => (J u - P u) + (1 - l) * (lo W u - J u) := by funext u; ring
    rw [e1, ee_add, hind, ee_smul] at h2
    have h3 : ∑ u, (J u - P u) * nb W.G (fun u => (1 - l) * (lo W u - J u)) u ≤
        (1 - l) * ∑ u, J u * nb W.G (fun u => lo W u - J u) u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [nb_smul]
      have := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl1) (hP0 u)) (nb_nonneg W.G hR0 u)
      linarith
    have h4 : W.uMass = ee W.G J + ee W.G (fun u => lo W u - J u) +
        ∑ u, J u * nb W.G (fun u => lo W u - J u) u := by
      have h5 := ee_add W.G J (fun u => lo W u - J u)
      have e2 : (fun u => J u + (lo W u - J u)) = lo W := by funext u; ring
      rw [e2, lo_edges] at h5
      linarith
    have h5 := ee_nonneg W.G hR0
    have h6 : (1 - l) ^ 2 * ee W.G (fun u => lo W u - J u) ≤
        (1 - l) * ee W.G (fun u => lo W u - J u) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h5
    have h7 : QCoord W ≤ (1 - l) * (W.uMass - ee W.G J) := by
      have h8 : W.uMass = aVal W * WCoord W + QCoord W := (coord W hl).1
      have h9 : (1 - l) * (W.uMass - ee W.G J) = (1 - l) * ee W.G (fun u => lo W u - J u) +
          (1 - l) * ∑ u, J u * nb W.G (fun u => lo W u - J u) u := by rw [h4]; ring
      linarith
    have h8 := mul_le_mul_of_nonneg_right h7 hM0.le
    have h9 : (1 - l) * (W.uMass - ee W.G J) * M = (M - aVal W + mass S) *
        (W.uMass - ee W.G J) := by linear_combination (-(W.uMass - ee W.G J)) * hlM
    linarith

end DHK4.Shoulder
