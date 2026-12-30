module

public import DHK4.Profile.PhiScalar
public import DHK4.Profile.HighCostLower
public import DHK4.Profile.ProfileUpper

/-! # PROFILE sections 3 and 4: `Φ ≤ 0` for the weighted high profile -/

@[expose] public section

namespace DHK4.Profile
open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts DHK4.Shoulder
open scoped BigOperators

/-! ## The scalar function `Φ` of (9) -/

noncomputable def Im (h e G p : ℝ) : ℝ := e + G - (h - 1 / 2) * p
noncomputable def Up (h e G p z w0 : ℝ) : ℝ :=
  p ^ 2 / 3 + z * (Im h e G p - 2 * (1 - h) * p / 3) + z ^ 2 * ((1 - h) ^ 2 / 3 - w0)
noncomputable def Jm (h p b s : ℝ) : ℝ := 2 * b * (s + (h - 1 / 2)) + b ^ 2 * p / 3

/-- `Φ` of (9); `w0` is the chosen lower bound for the high cost. -/
noncomputable def Phi (r b s z A B V w0 h e G p : ℝ) : ℝ :=
  (2 * s + (h - 1 / 2)) * Im h e G p - s ^ 2 * p - Jm h p b s * Up h e G p z w0
    - ((1 - h) - p) * (KK e r + G * A + V) + G * B * (2 * w0 - Im h e G p)
    - (1 - b) * (p * KK e r + G * (p * r - Im h e G p) / h)

/-! ## The profile -/

variable {k : ℕ} (W : WeightedK4Free k)

/-- `θ = Y / (x + a)`, zero for a zero denominator. -/
noncomputable def th (v : Fin k) : ℝ := (W.deg v - 1 / 2) / (degH W v + aVal W)
/-- `P = θ w` on the high side. -/
noncomputable def Pf (v : Fin k) : ℝ := th W v * hi W v

theorem hi_high {v : Fin k} (h : hi W v ≠ 0) : ¬ W.deg v < 1 / 2 := fun h2 => h (by
  unfold hi; exact ite_eq_left h2)

theorem th_facts {v : Fin k} (hv : ¬ W.deg v < 1 / 2) :
    0 ≤ th W v ∧ th W v ≤ 1 ∧ 0 ≤ degH W v + aVal W ∧
      th W v * (degH W v + aVal W) = W.deg v - 1 / 2 := by
  have h1 := degH_add_degL W v
  have h2 := degL_le_lam W v
  have h3 := not_lt.mp hv
  have h4 : W.deg v - 1 / 2 ≤ degH W v + aVal W := by unfold aVal; linarith
  have h5 : 0 ≤ degH W v + aVal W := by linarith
  refine ⟨div_nonneg (by linarith) h5, div_le_one_of_le₀ h4 h5, h5, ?_⟩
  rcases h5.eq_or_lt with h | h
  · rw [← h, mul_zero]; linarith
  · exact div_mul_cancel₀ _ h.ne'

theorem Pf_bounds (v : Fin k) : 0 ≤ Pf W v ∧ Pf W v ≤ hi W v := by
  unfold Pf
  by_cases h : hi W v = 0
  · simp [h]
  · obtain ⟨h0, h1, _, _⟩ := th_facts W (hi_high W h)
    exact ⟨mul_nonneg h0 (hi_nn W v), mul_le_of_le_one_left (hi_nn W v) h1⟩

theorem Pf_excess (v : Fin k) :
    Pf W v * (degH W v + aVal W) = hi W v * (W.deg v - 1 / 2) := by
  unfold Pf
  by_cases h : hi W v = 0
  · simp [h]
  · rw [← (th_facts W (hi_high W h)).2.2.2]; ring

theorem sum_excess : ∑ v, hi W v * (W.deg v - 1 / 2) = eps W + GVal W := by
  rw [eps_add_G_eq_Z]
  unfold ZVal hi
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- `I = Z - a p`. -/
theorem I_eq : ∑ v, Pf W v * degH W v
    = Im W.lam (eps W) (GVal W) (∑ v, Pf W v) := by
  have h : ∑ v, Pf W v * (degH W v + aVal W) = eps W + GVal W := by
    rw [← sum_excess]; exact Finset.sum_congr rfl fun v _ => Pf_excess W v
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at h
  unfold Im; unfold aVal at h; linarith

theorem p_nonneg : 0 ≤ ∑ v, Pf W v := Finset.sum_nonneg fun v _ => (Pf_bounds W v).1

theorem p_le_t : ∑ v, Pf W v ≤ 1 - W.lam := by
  have : ∑ v, hi W v = 1 - W.lam := hi_sum W
  rw [← this]; exact Finset.sum_le_sum fun v _ => (Pf_bounds W v).2

/-- `Z ≤ p / 2`. -/
theorem Z_le_half_p : eps W + GVal W ≤ (∑ v, Pf W v) / 2 := by
  rw [← sum_excess, Finset.sum_div]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Pf_excess W v]
  have h1 := degH_le_t W v
  have := mul_le_mul_of_nonneg_left (by unfold tVal at h1; unfold aVal; linarith :
    degH W v + aVal W ≤ 1 / 2) (Pf_bounds W v).1
  linarith

theorem highT_nb (v : Fin k) : highT W v = nb W.G (fun u => hi W u * (W.deg u - 1 / 2)) v := by
  unfold highT nb hi
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : W.G.Adj v u <;> by_cases h2 : W.deg u < 1 / 2 <;>
    simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_true, and_false, and_self, ite_true, ite_false,
      zero_mul]

/-- The first line of (7), by symmetry. -/
theorem swap_T (b : ℝ) : ∑ v, hi W v * ((1 - b * th W v) * highT W v)
    = ∑ v, Pf W v * ((degH W v + aVal W) * (degH W v - b * nb W.G (Pf W) v)) := by
  have h1 : ∑ v, hi W v * ((1 - b * th W v) * highT W v)
      = ∑ v, (hi W v - b * Pf W v) * nb W.G (fun u => hi W u * (W.deg u - 1 / 2)) v :=
    Finset.sum_congr rfl fun v _ => by rw [highT_nb]; unfold Pf; ring
  rw [h1, pair_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nb_sub, nb_smul, hi_nb, ← Pf_excess W v]; ring

theorem j_le_x (v : Fin k) : nb W.G (Pf W) v ≤ degH W v := by
  rw [← hi_nb]; exact nb_mono W.G (fun u => (Pf_bounds W u).2) v

/-- (7) and the integration of (8): the pointwise bound forces `Φ ≤ 0`. -/
theorem phi_of_pointwise (hF : W.FailsStrict (cExt : ℝ)) {r b s z A B V w0 : ℝ} (hb0 : 0 ≤ b)
    (hB : 0 ≤ B) (hs : 0 ≤ s + aVal W) (hz : z = 0 ∨ 1 ≤ z) (hw : w0 ≤ W.wMass)
    (hpt : ∀ v, ¬ W.deg v < 1 / 2 → (1 - b * th W v) * highT W v ≤
      (1 - th W v) * (KK (eps W) r + GVal W * (A - B * degH W v) + V)
        + (1 - b) * th W v * (KK (eps W) r + GVal W * (r - degH W v) / W.lam)
        + th W v * (degH W v - s - b * nb W.G (Pf W) v / 2) ^ 2) :
    Phi r b s z A B V w0 W.lam (eps W) (GVal W) (∑ v, Pf W v) ≤ 0 := by
  set K := KK (eps W) r with hK
  set G := GVal W with hG
  have hG0 : 0 ≤ G := GVal_nonneg W
  set p := ∑ v, Pf W v with hp
  have hI := I_eq W
  set I := ∑ v, Pf W v * degH W v with hIdef
  set U' := ee W.G (Pf W) with hU
  set Q := ∑ v, Pf W v * (degH W v - s - b * nb W.G (Pf W) v / 2) ^ 2 with hQ
  have hPj : ∑ v, Pf W v * nb W.G (Pf W) v = 2 * U' := by rw [hU]; unfold ee; ring
  have hPjj : ∑ v, Pf W v * nb W.G (Pf W) v ^ 2 ≤ 4 / 3 * p * U' :=
    second_moment W fun v => (Pf_bounds W v).1
  have hthi : ∑ v, hi W v = 1 - W.lam := hi_sum W
  have hhx : ∑ v, hi W v * degH W v = 2 * W.wMass := by
    rw [← hi_edges]; unfold ee
    simp only [hi_nb]; ring
  -- the upper bound, summed
  have hup : ∑ v, hi W v * ((1 - b * th W v) * highT W v) ≤
      (1 - W.lam - p) * (K + G * A + V) - G * B * (2 * W.wMass - I)
        + (1 - b) * (p * K + G * (p * r - I) / W.lam) + Q := by
    have h1 : ∑ v, hi W v * ((1 - b * th W v) * highT W v) ≤
        ∑ v, ((K + G * A + V) * hi W v - G * B * (hi W v * degH W v) - (K + G * A + V) * Pf W v
          + G * B * (Pf W v * degH W v) + (1 - b) * (K + G * r / W.lam) * Pf W v
          - (1 - b) * (G / W.lam) * (Pf W v * degH W v)
          + Pf W v * (degH W v - s - b * nb W.G (Pf W) v / 2) ^ 2) := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : hi W v = 0
      · have : Pf W v = 0 := by unfold Pf; rw [h, mul_zero]
        simp [h, this]
      · refine (mul_le_mul_of_nonneg_left (hpt v (hi_high W h)) (hi_nn W v)).trans (le_of_eq ?_)
        unfold Pf; ring
    refine h1.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hthi, hhx, ← hp, ← hIdef, ← hQ]; ring
  -- the exact value, by symmetry
  have hval : ∑ v, hi W v * ((1 - b * th W v) * highT W v)
      = (2 * s + aVal W) * I - s ^ 2 * p - b * (s + aVal W) * (2 * U')
        - b ^ 2 / 4 * ∑ v, Pf W v * nb W.G (Pf W) v ^ 2 + Q := by
    rw [swap_T, ← hPj, hIdef, hp, hQ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  -- `U' ≤ U`
  have hUU : U' ≤ Up W.lam (eps W) G p z w0 := by
    have h := weighted_profile_upper_proof W hF (Pf W) z w0
      (fun v => ⟨(Pf_bounds W v).1, (Pf_bounds W v).2.trans (by linarith [split W v, lo_nn W v])⟩)
      (fun v hv => by unfold Pf hi; rw [ite_eq_left hv, mul_zero]) hz hw
    dsimp only at h
    rw [← hIdef, hI] at h
    exact h
  have hJ : 0 ≤ Jm W.lam p b s := by
    unfold Jm
    have h1 : 0 ≤ s + (W.lam - 1 / 2) := hs
    have h2 := p_nonneg W
    positivity
  have h1 := mul_le_mul_of_nonneg_left hUU hJ
  have h2 := mul_le_mul_of_nonneg_left hPjj (by positivity : 0 ≤ b ^ 2 / 4)
  have h3 := mul_le_mul_of_nonneg_left hw (mul_nonneg hG0 hB)
  have h4 : Jm W.lam p b s * U' = b * (s + aVal W) * (2 * U') + b ^ 2 / 4 * (4 / 3 * p * U') := by
    unfold Jm aVal; ring
  unfold Phi
  rw [← hI]
  have ha : aVal W = W.lam - 1 / 2 := rfl
  rw [hval] at hup
  rw [← ha]
  linarith

/-- **(9).** All side conditions are scalar; `X` only has to bound the high degrees past `r`. -/
theorem phi_nonpos (hF : W.FailsStrict (cExt : ℝ)) {l E g G1 X r b s z A B V w0 : ℝ}
    (hl : 0 < l) (hlh : l ≤ W.lam) (he : 2 * FVal < eps W) (hE : eps W ≤ E)
    (hg0 : 0 ≤ g) (hg : g ≤ GVal W) (hG1 : GVal W ≤ G1)
    (hr : 0 < r) (hr2 : r < 1 / 2) (hgap : (E / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hB : 0 ≤ B) (hV : 0 ≤ V) (hs : 1 / 2 ≤ s + l)
    (hz : z = 0 ∨ 1 ≤ z) (hw : w0 ≤ W.wMass)
    (hleft : ∀ x, 0 ≤ x → x ≤ r → r - x ≤ (A - B * x) * (1 / 2 - x))
    (hX : ∀ v, ¬ W.deg v < 1 / 2 → r ≤ degH W v → degH W v ≤ X)
    (hright : r < X → Tp E X - KK E r ≤ V + min (g * (A - B * X)) (G1 * (A - B * X)) ∧
      (b = 1 ∨ (s ≤ (1 - b / 2) * r ∧ ∀ y, r ≤ y → y ≤ X →
        (1 - b) * (Sl E X r + G1 / l) * (y - r) ≤ ((1 - b / 2) * y - s) ^ 2))) :
    Phi r b s z A B V w0 W.lam (eps W) (GVal W) (∑ v, Pf W v) ≤ 0 := by
  have hgap' : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : eps W / 2 - FVal ≤ E / 2 - FVal)
      (by linarith : 0 ≤ 1 - 2 * r)
    linarith
  refine phi_of_pointwise W hF hb0 hB (by unfold aVal; linarith) hz hw fun v hv => ?_
  obtain ⟨t0, t1, f0, f1⟩ := th_facts W hv
  have hx0 : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
  rcases le_or_gt (degH W v) r with hx | hx
  · have hT := T_left hF hv hr hr2 hgap' hx
    have hBv : degL W v = 1 / 2 - degH W v + th W v * (degH W v + aVal W) := by
      rw [f1]; linarith [degH_add_degL W v]
    rw [hBv] at hT
    have h1 := match_left (h := W.lam) (GVal_nonneg W) hV hr2 hb0 hb1 t0 t1 hx f0
      (by unfold aVal; ring) (hleft _ hx0 hx) hT
    have h2 := mul_nonneg t0 (sq_nonneg (degH W v - s - b * nb W.G (Pf W) v / 2))
    linarith
  · have hxX := hX v hv hx.le
    obtain ⟨h1, h2⟩ := hright (lt_of_lt_of_le hx hxX)
    have hT : highT W v ≤ Tp (eps W) (degH W v) := by
      unfold Tp
      split_ifs with h
      · exact T_mid hF hv hr hr2 hgap' hx.le h
      · exact T_right hF hv hr hr2 hgap' (not_le.mp h).le
    exact match_right he hE hg0 hg hG1 hB hr hr2 hb0 hb1 t0 t1 hx.le hxX hl hlh (j_le_x W v) hT h1 h2

end DHK4.Profile
