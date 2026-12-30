module

public import DHK4.Shoulder.Saving

/-! The first half bound along a segment of profiles, with the saving inside the gap condition. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts DHK4.Cover.Scaled
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- If the gap is positive along the segment from `P` to a cheap half `Q`, the first alternative
holds at `P`. -/
theorem half_path (P Q : Fin k → ℝ) (hF : W.FailsStrict (cExt : ℝ))
    (hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u) (hQ : ∀ u, 0 ≤ Q u ∧ Q u ≤ W.w u)
    (hb : ∑ u, P u ≤ 1 / 2) (hQm : ∑ u, Q u = 1 / 2) (hQe : ee W.G Q ≤ 1 / 16)
    (hgap : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ m : ℝ, m = (1 - s) * (∑ u, P u) + s * (1 / 2) →
      0 < FVal * m ^ 2 - (eps W / 2 - FVal) * (1 - 2 * m) +
        (m ^ 2 / 4 - ee W.G (fun u => (1 - s) * P u + s * Q u))) :
    ∑ u, P u * (W.deg u - 1 / 2) ≤ eps W / 2 - FVal * (1 - ∑ u, P u) ^ 2 -
      ((∑ u, P u) ^ 2 / 4 - ee W.G P) := by
  let R : ℝ → Fin k → ℝ := fun s u => (1 - s) * P u + s * Q u
  let mass : ℝ → ℝ := fun s => (1 - s) * (∑ u, P u) + s * (1 / 2)
  let dm : ℝ → ℝ := fun s => (1 - s) * (∑ u, P u * W.deg u) + s * (∑ u, Q u * W.deg u)
  have hRm : ∀ s, ∑ u, R s u = mass s := fun s => by
    change ∑ u, ((1 - s) * P u + s * Q u) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQm]
  have hRd : ∀ s, ∑ u, R s u * W.deg u = dm s := fun s => by
    change ∑ u, ((1 - s) * P u + s * Q u) * W.deg u = _
    change _ = (1 - s) * (∑ u, P u * W.deg u) + s * (∑ u, Q u * W.deg u)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hR : ∀ s, 0 ≤ s → s ≤ 1 → ∀ u, 0 ≤ R s u ∧ R s u ≤ W.w u := fun s h0 h1 u => by
    have a := mul_le_mul_of_nonneg_left (hP u).2 (sub_nonneg.mpr h1)
    have b := mul_le_mul_of_nonneg_left (hQ u).2 h0
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hP u).1) (mul_nonneg h0 (hQ u).1),
      by change (1 - s) * P u + s * Q u ≤ _; linarith⟩
  have hm2 : ∀ s, 0 ≤ s → s ≤ 1 → mass s ≤ 1 / 2 := fun s h0 h1 => by
    have := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h1)
    change (1 - s) * (∑ u, P u) + s * (1 / 2) ≤ _
    linarith
  have hdens : W.density = eps W + 1 / 2 := by unfold eps; ring
  let L : ℝ → ℝ := fun s => W.density * mass s - dm s
  -- positive `L` at any point where the first alternative holds; no zero of `L`
  have hne : ∀ s, 0 ≤ s → s ≤ 1 → L s ≠ 0 := by
    intro s h0 h1 hL
    have hg := hgap s h0 h1 (mass s) rfl
    have halt := alternative W (R s) hF (hR s h0 h1) (by rw [hRm]; exact hm2 s h0 h1)
    rw [hRm, hRd] at halt
    have hL' : dm s = (eps W + 1 / 2) * mass s := by
      change W.density * mass s - dm s = 0 at hL
      rw [hdens] at hL; linarith
    rw [hL', hdens] at halt
    change 0 < FVal * mass s ^ 2 - (eps W / 2 - FVal) * (1 - 2 * mass s) +
        (mass s ^ 2 / 4 - ee W.G (R s)) at hg
    unfold FVal at hg
    rcases halt with h | h <;> linarith
  have hL1 : 0 < L 1 := by
    have halt := alternative W (R 1) hF (hR 1 zero_le_one le_rfl)
      (by rw [hRm]; exact hm2 1 zero_le_one le_rfl)
    have hR1 : R 1 = Q := by funext u; change (1 - 1) * P u + 1 * Q u = Q u; ring
    have hm1 : mass 1 = 1 / 2 := by change (1 - 1) * _ + 1 * (1 / 2 : ℝ) = _; ring
    rw [hRm, hRd, hR1, hm1] at halt
    change 0 < W.density * mass 1 - dm 1
    rw [hm1]
    have hc : (1 : ℝ) / 16 < (cExt : ℝ) := by norm_num [cExt]
    rcases halt with h | h <;> linarith
  have hLaff : ∀ s, L s = (1 - s) * L 0 + s * L 1 := fun s => by
    change W.density * ((1 - s) * (∑ u, P u) + s * (1 / 2)) -
      ((1 - s) * (∑ u, P u * W.deg u) + s * (∑ u, Q u * W.deg u)) =
      (1 - s) * (W.density * ((1 - 0) * (∑ u, P u) + 0 * (1 / 2)) -
        ((1 - 0) * (∑ u, P u * W.deg u) + 0 * (∑ u, Q u * W.deg u))) +
      s * (W.density * ((1 - 1) * (∑ u, P u) + 1 * (1 / 2)) -
        ((1 - 1) * (∑ u, P u * W.deg u) + 1 * (∑ u, Q u * W.deg u)))
    ring
  have hL0 : 0 < L 0 := by
    by_contra hn
    have h0 : L 0 ≤ 0 := not_lt.mp hn
    have hd : 0 < L 1 - L 0 := by linarith
    refine hne (-L 0 / (L 1 - L 0)) (div_nonneg (by linarith) hd.le)
      ((div_le_one hd).mpr (by linarith)) ?_
    rw [hLaff]
    field_simp
    ring
  have hR0 : R 0 = P := by funext u; change (1 - 0) * P u + 0 * Q u = P u; ring
  have hm0 : mass 0 = ∑ u, P u := by change (1 - 0) * _ + 0 * (1 / 2 : ℝ) = _; ring
  have hd0 : dm 0 = ∑ u, P u * W.deg u := by change (1 - 0) * _ + 0 * _ = _; ring
  have hL0' : 0 < W.density * (∑ u, P u) - ∑ u, P u * W.deg u := by
    rw [← hm0, ← hd0]; exact hL0
  refine rearrange W P ?_
  rcases alternative W P hF hP hb with h | h
  · exact h
  · have := mul_pos (by linarith : 0 < 2 * (1 - ∑ u, P u)) hL0'
    linarith

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The profile `A + f J` in the neighbourhood of a high vertex. -/
theorem highT_path (hF : W.FailsStrict (cExt : ℝ)) (v : Fin k) (hv : ¬ W.deg v < 1 / 2) (f : ℝ)
    (hf0 : 0 ≤ f) (hB : 0 < degL W v) (hb : degH W v + f * degL W v ≤ 1 / 2)
    (hgap : ∀ f' m : ℝ, f ≤ f' → f' ≤ 1 → m = degH W v + f' * degL W v → m ≤ 1 / 2 →
      0 < FVal * m ^ 2 - (eps W / 2 - FVal) * (1 - 2 * m) +
        (m ^ 2 / 4 - ee W.G (fun u => nbH W v u + f' * nbL W v u))) :
    highT W v ≤ eps W / 2 - FVal * (1 - (degH W v + f * degL W v)) ^ 2 + f * GVal W -
      ((degH W v + f * degL W v) ^ 2 / 4 - ee W.G (fun u => nbH W v u + f * nbL W v u)) := by
  have hdeg := degH_add_degL W v
  set x := degH W v with hx
  set B := degL W v with hBd
  set f1 := (1 / 2 - x) / B with hf1
  have hf1B : f1 * B = 1 / 2 - x := div_mul_cancel₀ _ hB.ne'
  have hff : f ≤ f1 := (le_div_iff₀ hB).mpr (by linarith)
  have hf11 : f1 ≤ 1 := (div_le_one hB).mpr (by linarith)
  have hmass : ∀ g : ℝ, ∑ u, (nbH W v u + g * nbL W v u) = x + g * B := fun g => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, nbH_mass, nbL_mass]
  have hprof : ∀ g : ℝ, 0 ≤ g → g ≤ 1 → ∀ u, 0 ≤ nbH W v u + g * nbL W v u ∧
      nbH W v u + g * nbL W v u ≤ W.w u := fun g h0 h1 u => by
    refine ⟨add_nonneg (nbH_nn W v u) (mul_nonneg h0 (nbL_nn W v u)), ?_⟩
    have h2 := split W u
    have h3 := mul_le_mul_of_nonneg_right h1 (nbL_nn W v u)
    have h4 := nbL_le W v u
    have h5 : nbH W v u ≤ hi W u := by
      unfold nbH; split_ifs
      · exact le_rfl
      · exact hi_nn W u
    linarith
  have hsupp : ∀ g : ℝ, ∀ u, nbH W v u + g * nbL W v u ≠ 0 → W.G.Adj v u := by
    intro g u hu
    by_contra ha
    have h1 : nbH W v u = 0 := by by_contra q; exact ha (nbH_supp W q).1
    have h2 : nbL W v u = 0 := by by_contra q; exact ha (nbL_supp W q)
    exact hu (by rw [h1, h2]; ring)
  have hQe : ee W.G (fun u => nbH W v u + f1 * nbL W v u) ≤ 1 / 16 := by
    have := mantel W.G (fun u => (hprof f1 (hf0.trans hff) hf11 u).1)
      (W.triFree_nbhd v (hsupp f1))
    rw [hmass, hf1B] at this
    linarith
  have h := half_path W (fun u => nbH W v u + f * nbL W v u)
    (fun u => nbH W v u + f1 * nbL W v u) hF (hprof f hf0 (hff.trans hf11))
    (hprof f1 (hf0.trans hff) hf11) (by rw [hmass]; exact hb) (by rw [hmass, hf1B]; ring) hQe
    (by
      intro s h0 h1 m hm
      rw [hmass] at hm
      have e1 : (fun u => (1 - s) * (nbH W v u + f * nbL W v u) +
          s * (nbH W v u + f1 * nbL W v u)) =
          fun u => nbH W v u + ((1 - s) * f + s * f1) * nbL W v u := by funext u; ring
      rw [e1]
      have h2 := mul_le_mul_of_nonneg_left hff h0
      refine hgap ((1 - s) * f + s * f1) m (by linarith) ?_ ?_ ?_
      · have := mul_le_mul_of_nonneg_left hf11 h0
        have := mul_le_mul_of_nonneg_left (hff.trans hf11) (sub_nonneg.mpr h1)
        linarith
      · rw [hm]; linear_combination (-s) * hf1B
      · rw [hm]
        have := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h1)
        linarith)
  rw [hmass] at h
  -- the linear term
  have hlin : ∑ u, (nbH W v u + f * nbL W v u) * (W.deg u - 1 / 2) =
      highT W v - f * ∑ u, nbL W v u * (1 / 2 - W.deg u) := by
    unfold highT
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold nbH nbL hi lo
    by_cases ha : W.G.Adj v u <;> by_cases hu : W.deg u < 1 / 2 <;>
      simp only [ha, hu, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and,
        false_and, ite_true, ite_false] <;> ring
  have hg : ∑ u, nbL W v u * (1 / 2 - W.deg u) ≤ GVal W := by
    rw [← lo_gap_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : W.deg u < 1 / 2
    · exact mul_le_mul_of_nonneg_right (nbL_le W v u) (by linarith)
    · have h0 : lo W u = 0 := by unfold lo; rw [ite_eq_right hu]
      have h1 : nbL W v u = 0 := le_antisymm (h0 ▸ nbL_le W v u) (nbL_nn W v u)
      rw [h0, h1]
  rw [hlin] at h
  have := mul_le_mul_of_nonneg_left hg hf0
  linarith

end DHK4.Shoulder
