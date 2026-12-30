module

public import DHK4.Shoulder.Sound6

/-! Third floor for the missed mass. On a low vertex the low degree plus the gap is `ω = 1/2 - d_H ≥ a`.
Averaging the bounds for `∫_I ω` over the neighbourhoods inside `J = N(y) ∩ L` shows that the deficit
`δ = ω - a` sits on vertices with almost no neighbours in `J`; this caps `2 e(J)`. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- `ω v = a + δ v`. -/
noncomputable def omg (v : Fin k) : ℝ := 1 / 2 - degH W v

theorem omg_eq (v : Fin k) : omg W v = aVal W + missDelta W v := by
  unfold omg aVal missDelta tVal; ring

theorem degH_nn (v : Fin k) : 0 ≤ degH W v := by
  rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v

/-- What an independent low profile of mass `i` allows for `F = ∫ ω`. -/
def IndF (i F : ℝ) : Prop :=
  F ≤ i / 2 ∧
  (i ≤ aVal W → F ≤ W.uMass + 2 * (W.lam - i) * GVal W - 4 * CVal W * (W.lam - i) ^ 2) ∧
  (aVal W ≤ i → F ≤ i * WCoord W)

theorem ind_low (hF : W.FailsStrict (cExt : ℝ)) (he : 0 ≤ eps W) (I : Fin k → ℝ)
    (h0 : ∀ v, 0 ≤ I v) (h1 : ∀ v, I v ≤ lo W v) (hI : ee W.G I = 0)
    (hi : ∑ v, I v ≤ aVal W) :
    ∑ v, I v * omg W v ≤ W.uMass + 2 * (W.lam - ∑ v, I v) * GVal W -
      4 * CVal W * (W.lam - ∑ v, I v) ^ 2 := by
  have hz : ∀ v, ¬ W.deg v < 1 / 2 → I v = 0 := fun v hv => by
    have h2 := h1 v
    unfold lo at h2
    rw [ite_eq_right hv] at h2
    exact le_antisymm h2 (h0 v)
  have hpt : ∑ v, I v * omg W v = ∑ v, I v * degL W v + ∑ v, I v * (1 / 2 - W.deg v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold omg
    rw [← degH_add_degL W v]; ring
  have hG0 : 0 ≤ ∑ v, I v * (1 / 2 - W.deg v) := by
    refine Finset.sum_nonneg fun v _ => ?_
    by_cases hv : W.deg v < 1 / 2
    · exact mul_nonneg (h0 v) (by linarith)
    · rw [hz v hv, zero_mul]
  rw [hpt]
  set GI := ∑ v, I v * (1 / 2 - W.deg v) with hGI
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
  have hg : ∑ v, 1 / (2 * b) * (lo W v - I v) * (1 / 2 - W.deg v) =
      1 / (2 * b) * (GVal W - GI) := by
    rw [← lo_gap_sum, hGI, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [ee_smul, hc, hg] at h
  have h4 := mul_lt_mul_of_pos_left h (by positivity : 0 < (2 * b) ^ 2)
  have e1 : (2 * b) ^ 2 * ((1 / (2 * b)) ^ 2 * (W.uMass - ∑ v, I v * degL W v) +
      1 / (2 * b) * (GVal W - GI)) = W.uMass - ∑ v, I v * degL W v + 2 * b * (GVal W - GI) := by
    field_simp
  rw [e1] at h4
  have h5 := mul_nonneg (by linarith : 0 ≤ 2 * b - 1) hG0
  linarith

theorem indF_of (hF : W.FailsStrict (cExt : ℝ)) (hl : 1 / 2 < W.lam) (he : 0 ≤ eps W)
    (I : Fin k → ℝ) (h0 : ∀ v, 0 ≤ I v) (h1 : ∀ v, I v ≤ lo W v) (hI : ee W.G I = 0) :
    IndF W (∑ v, I v) (∑ v, I v * omg W v) := by
  have ha : 0 < aVal W := by unfold aVal; linarith
  refine ⟨?_, fun hi => ind_low W hF he I h0 h1 hI hi, fun hi => ?_⟩
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    have := mul_nonneg (h0 v) (degH_nn W v)
    unfold omg
    linarith
  · set i := ∑ v, I v with hid
    have hi0 : 0 < i := ha.trans_le hi
    obtain ⟨z, hz⟩ : ∃ z, z = aVal W / i := ⟨_, rfl⟩
    have hz0 : 0 < z := by rw [hz]; positivity
    have hz1 : z ≤ 1 := by rw [hz]; exact (div_le_one hi0).mpr hi
    have hzi : z * i = aVal W := by rw [hz]; exact div_mul_cancel₀ _ hi0.ne'
    have hm : ∑ v, z * I v = aVal W := by rw [← Finset.mul_sum]; exact hzi
    have key := ind_low W hF he (fun v => z * I v) (fun v => mul_nonneg hz0.le (h0 v))
      (fun v => (mul_le_of_le_one_left (h0 v) hz1).trans (h1 v))
      (by rw [ee_smul, hI, mul_zero]) hm.le
    rw [hm] at key
    have e1 : ∑ v, z * I v * omg W v = z * ∑ v, I v * omg W v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
    have e2 : W.lam - aVal W = 1 / 2 := by unfold aVal; ring
    have hu := (coord W hl).1
    rw [e1, e2, hu] at key
    unfold QCoord at key
    have h3 : z * ∑ v, I v * omg W v ≤ z * (i * WCoord W) := by
      have : z * (i * WCoord W) = aVal W * WCoord W := by rw [← mul_assoc, hzi]
      rw [this]; linarith
    exact le_of_mul_le_mul_left h3 hz0

/-- The bounds for the neighbourhood of `u` inside `J = N(y) ∩ L`. -/
theorem indF_nbhd (hF : W.FailsStrict (cExt : ℝ)) (hl : 1 / 2 < W.lam) (he : 0 ≤ eps W)
    (y u : Fin k) (hyu : W.G.Adj y u) :
    IndF W (nb W.G (nbL W y) u) (nb W.G (fun z => nbL W y z * omg W z) u) := by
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
  have h1 := indF_of W hF hl he I hI0 hI1 hIe
  have h2 : ∑ v, I v * omg W v = nb W.G (fun z => nbL W y z * omg W z) u := by
    unfold nb
    refine Finset.sum_congr rfl fun v _ => ?_
    change (if W.G.Adj u v then nbL W y v else 0) * omg W v = _
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [h2] at h1
  exact h1

/-- A pointwise inequality in (inner degree `d`, `ω`, `F`) caps the edges inside `J`. -/
theorem deg_cap (hF : W.FailsStrict (cExt : ℝ)) (hl : 1 / 2 < W.lam) (he : 0 ≤ eps W)
    {τ : ℝ} (hτ : TauGe W τ) (al be A : ℝ) (hal : 0 ≤ al)
    (hpt : ∀ d ω F : ℝ, 0 ≤ d → d ≤ W.lam - τ → d ≤ ω → aVal W ≤ ω → ω ≤ 1 / 2 → IndF W d F →
      d + al * (ω - aVal W) + be * F ≤ A + be * ω * d) (y : Fin k) :
    ∑ v, nbL W y v * nb W.G (nbL W y) v ≤
      A * degL W y - al * (DVal W - tVal W * missM W y) := by
  set J := nbL W y with hJ
  have hJ0 : ∀ v, 0 ≤ J v := nbL_nn W y
  have h1 : ∑ u, J u * (nb W.G J u + al * (omg W u - aVal W) +
      be * nb W.G (fun z => J z * omg W z) u) ≤ ∑ u, J u * (A + be * omg W u * nb W.G J u) := by
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : W.G.Adj y u ∧ W.deg u < 1 / 2
    · refine mul_le_mul_of_nonneg_left ?_ (hJ0 u)
      have h2 : nb W.G J u ≤ degL W u := by rw [← lo_nb]; exact nb_mono W.G (nbL_le W y) u
      have h3 := missDelta_nn W u
      refine hpt _ _ _ (nb_nonneg W.G hJ0 u) (inner_deg W hτ y u hu.1) ?_ ?_ ?_
        (indF_nbhd W hF hl he y u hu.1)
      · unfold omg; linarith [degH_add_degL W u]
      · rw [omg_eq]; linarith
      · unfold omg; linarith [degH_nn W u]
    · have : J u = 0 := by
        change nbL W y u = 0
        unfold nbL lo
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hu
        · rfl
        · rfl
      rw [this, zero_mul, zero_mul]
  have h2 := pair_comm W.G (fun v => J v * omg W v) J
  have e1 : ∑ u, J u * (nb W.G J u + al * (omg W u - aVal W) +
      be * nb W.G (fun z => J z * omg W z) u) = ∑ u, J u * nb W.G J u +
      al * ∑ u, J u * missDelta W u + be * ∑ u, J u * nb W.G (fun z => J z * omg W z) u := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [omg_eq]; ring
  have e2 : ∑ u, J u * (A + be * omg W u * nb W.G J u) = A * degL W y +
      be * ∑ u, J u * omg W u * nb W.G J u := by
    rw [← nbL_mass, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [e1, e2] at h1
  have h3 : DVal W - tVal W * missM W y ≤ ∑ u, J u * missDelta W u := by
    have e3 : tVal W * missM W y = ∑ u, (lo W u - J u) * tVal W := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, lo_sum, nbL_mass]
      unfold missM; ring
    rw [DVal_eq_low W hl, e3, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have h4 : missDelta W u ≤ tVal W := by unfold missDelta; linarith [degH_nn W u]
    have := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr (nbL_le W y u))
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 hal
  have h6 : be * ∑ u, J u * omg W u * nb W.G J u =
      be * ∑ u, J u * nb W.G (fun z => J z * omg W z) u := by rw [h2]
  linarith

end DHK4.Shoulder
