module

public import DHK4.Shoulder.Inner

/-! Affine bound for the degree integral of an independent low profile, and the floor `r₀`. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- Balancing an independent low profile `I` against the high side (paper (10)), solved for
`∫_I d_L`. -/
theorem ind_balance (hF : W.FailsStrict (cExt : ℝ)) (he : 0 < eps W) (hl1 : W.lam < 1)
    (I : Fin k → ℝ) (hI0 : ∀ v, 0 ≤ I v) (hI1 : ∀ v, I v ≤ lo W v) (hIe : ee W.G I = 0)
    (i : ℝ) (hIm : ∑ v, I v = i) (hi0 : 0 < i) (hil : i ≤ W.lam) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      (4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 + ρ * ∑ v, I v * degL W v ≤
          ρ * (1 / 2 + eps W) * i - ρ ^ 2 * (eps W * W.lam + GVal W) + ρ ^ 2 * W.wMass ∨
        4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 + ρ * ∑ v, I v * degL W v ≤
          ρ * (1 / 2 + eps W) * i - ρ ^ 2 * (eps W * W.lam + GVal W) + ρ ^ 2 * W.wMass +
            (eps W / 2 - FVal) * (1 - 2 * (i + ρ * tVal W))) := by
  have ht : 0 < tVal W := by unfold tVal; linarith
  have hG := GVal_nonneg W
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
    rw [← lo_gap_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : W.deg v < 1 / 2
    · exact mul_le_mul_of_nonneg_right (hI1 v) (by linarith)
    · have h0 : lo W v = 0 := by unfold lo; rw [ite_eq_right hv]
      rw [hIlow v hv, h0]
  have hE : 0 < eps W * W.lam + GVal W := by
    have := mul_pos he (hi0.trans_le hil)
    linarith
  set ρ := (eps W * i + g) / (eps W * W.lam + GVal W) with hρ
  have hρe : ρ * (eps W * W.lam + GVal W) = eps W * i + g := div_mul_cancel₀ _ hE.ne'
  have hρ0 : 0 < ρ := div_pos (by have := mul_pos he hi0; linarith) hE
  have hρ1 : ρ ≤ 1 := (div_le_one hE).mpr
    (add_le_add (mul_le_mul_of_nonneg_left hil he.le) hgG)
  let P : Fin k → ℝ := fun v => I v + ρ * hi W v
  have hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u := fun u => by
    have h3 := hi_nn W u
    refine ⟨add_nonneg (hI0 u) (mul_nonneg hρ0.le h3), ?_⟩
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
  have hPe : ee W.G P = ρ * (i / 2 - g - ∑ v, I v * degL W v) + ρ ^ 2 * W.wMass := by
    have h3 := ee_add W.G I (fun u => ρ * hi W u)
    have h4 : ∑ v, I v * nb W.G (fun u => ρ * hi W u) v =
        ρ * (i / 2 - g - ∑ v, I v * degL W v) := by
      rw [← hId, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [nb_smul, hi_nb]
      have := degH_add_degL W v
      rw [show degH W v = W.deg v - degL W v by linarith]
      ring
    rw [hIe, ee_smul, hi_edges, h4] at h3
    change ee W.G (fun u => I u + ρ * hi W u) = _
    linarith
  refine ⟨ρ, hρ0, hρ1, ?_⟩
  have hge : ρ * (eps W * i + g) = ρ ^ 2 * (eps W * W.lam + GVal W) := by rw [← hρe]; ring
  rcases balanced_cost W hF P _ (by have := mul_pos hρ0 ht; linarith) hP hPm hPd with h | h
  · left; rw [hPe] at h; linarith
  · right; rw [hPe] at h; linarith

/-- The affine bound `∫_I d_L ≤ V + π i` from its three regimes. -/
theorem ind_affine (hF : W.FailsStrict (cExt : ℝ)) (he : 0 < eps W) (hl1 : W.lam < 1)
    (V π i1 i2 μ : ℝ) (hV : 0 ≤ V) (hV1 : i1 / 2 ≤ V + π * i1) (hi1 : 0 ≤ i1)
    (hi2 : i2 ≤ aVal W)
    (hcov : ∀ i, i1 ≤ i → i ≤ i2 → W.uMass + 2 * (W.lam - i) * GVal W -
      4 * CVal W * (W.lam - i) ^ 2 ≤ V + π * i)
    (hbal : ∀ i ρ, 0 ≤ i → i2 ≤ i → i ≤ μ → 0 < ρ → ρ ≤ 1 →
      ρ * (1 / 2 + eps W) * i - ρ ^ 2 * (eps W * W.lam + GVal W) + ρ ^ 2 * W.wMass -
          4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 < ρ * (V + π * i) ∧
      ρ * (1 / 2 + eps W) * i - ρ ^ 2 * (eps W * W.lam + GVal W) + ρ ^ 2 * W.wMass +
          (eps W / 2 - FVal) * (1 - 2 * (i + ρ * tVal W)) -
          4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 < ρ * (V + π * i))
    (I : Fin k → ℝ) (hI0 : ∀ v, 0 ≤ I v) (hI1 : ∀ v, I v ≤ lo W v) (hIe : ee W.G I = 0)
    (hm : ∑ v, I v ≤ μ) : ∑ v, I v * degL W v ≤ V + π * ∑ v, I v := by
  set i := ∑ v, I v with hidef
  have hi0 : 0 ≤ i := Finset.sum_nonneg fun v _ => hI0 v
  have hhalf : ∑ v, I v * degL W v ≤ i / 2 := by
    rw [hidef, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : W.deg v < 1 / 2
    · have : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
      have := mul_le_mul_of_nonneg_left
        (by linarith [degH_add_degL W v] : degL W v ≤ 1 / 2) (hI0 v)
      linarith
    · have h := hI1 v
      unfold lo at h
      rw [ite_eq_right hv] at h
      rw [le_antisymm h (hI0 v)]; simp
  rcases le_or_gt i i1 with h1 | h1
  · rcases hi1.eq_or_lt with q | q
    · have : i = 0 := le_antisymm (by rw [q]; exact h1) hi0
      rw [this] at hhalf ⊢
      linarith
    · have e : i1 * (V + π * i - i / 2) = (i1 - i) * V + i * (V + π * i1 - i1 / 2) := by ring
      have h2 : 0 ≤ i1 * (V + π * i - i / 2) := by
        rw [e]
        exact add_nonneg (mul_nonneg (by linarith) hV) (mul_nonneg hi0 (by linarith))
      have := nonneg_of_mul_nonneg_right h2 q
      linarith
  rcases le_or_gt i i2 with h2 | h2
  · have := remainder_cost W hF he.le I hI0 hI1 hIe (h2.trans hi2)
    rw [← hidef] at this
    linarith [hcov i h1.le h2]
  · have hil : i ≤ W.lam := by
      rw [hidef, ← lo_sum]; exact Finset.sum_le_sum fun v _ => hI1 v
    obtain ⟨ρ, hρ0, hρ1, h⟩ := ind_balance W hF he hl1 I hI0 hI1 hIe i rfl
      (lt_of_le_of_lt hi1 h1) hil
    obtain ⟨b1, b2⟩ := hbal i ρ hi0 h2.le hm hρ0 hρ1
    have : ρ * ∑ v, I v * degL W v ≤ ρ * (V + π * i) := by
      rcases h with h | h <;> linarith
    exact le_of_mul_le_mul_left this hρ0

/-- The neighbourhoods inside `N(y) ∩ L` are independent. -/
theorem inner_affine {V π τ : ℝ} (hτ : TauGe W τ)
    (h : ∀ I : Fin k → ℝ, (∀ v, 0 ≤ I v) → (∀ v, I v ≤ lo W v) → ee W.G I = 0 →
      ∑ v, I v ≤ W.lam - τ → ∑ v, I v * degL W v ≤ V + π * ∑ v, I v)
    (y u : Fin k) (hyu : W.G.Adj y u) :
    nb W.G (fun z => nbL W y z * degL W z) u ≤ V + π * nb W.G (nbL W y) u := by
  let I : Fin k → ℝ := fun z => if W.G.Adj u z then nbL W y z else 0
  have hI0 : ∀ v, 0 ≤ I v := fun v => by
    change 0 ≤ if W.G.Adj u v then nbL W y v else 0
    split_ifs
    · exact nbL_nn W y v
    · exact le_rfl
  have hI1 : ∀ v, I v ≤ lo W v := fun v => by
    change (if W.G.Adj u v then nbL W y v else 0) ≤ lo W v
    split_ifs
    · exact nbL_le W y v
    · exact lo_nn W v
  have hsupp : ∀ v, I v ≠ 0 → W.G.Adj u v ∧ W.G.Adj y v := by
    intro v hv
    change (if W.G.Adj u v then nbL W y v else 0) ≠ 0 at hv
    unfold nbL at hv
    split_ifs at hv with h1 h2
    · exact ⟨h1, h2⟩
    · exact absurd rfl hv
    · exact absurd rfl hv
  have hIe : ee W.G I = 0 := by
    unfold ee nb
    rw [Finset.sum_eq_zero fun v _ => ?_, mul_zero]
    by_cases hv : I v = 0
    · rw [hv, zero_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ?_)
    split_ifs with ha
    · by_contra hz
      obtain ⟨a1, a2⟩ := hsupp v hv
      obtain ⟨b1, b2⟩ := hsupp z hz
      exact W.no_k4 hyu a2 b2 a1 b1 ha
    · rfl
  have hm : ∑ v, I v = nb W.G (nbL W y) u := rfl
  have h1 := h I hI0 hI1 hIe (by rw [hm]; exact inner_deg W hτ y u hyu)
  have h2 : ∑ v, I v * degL W v = nb W.G (fun z => nbL W y z * degL W z) u := by
    unfold nb
    refine Finset.sum_congr rfl fun v _ => ?_
    change (if W.G.Adj u v then nbL W y v else 0) * degL W v = _
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [h2, hm] at h1
  exact h1

end DHK4.Shoulder
