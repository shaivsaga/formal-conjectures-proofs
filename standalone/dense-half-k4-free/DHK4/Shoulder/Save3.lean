module

public import DHK4.Shoulder.HalfPath
public import DHK4.Shoulder.Cover3

/-! Bounds for the high excess in a neighbourhood, with the saving from the inner cover number. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- Cost of `A + f J` when every high neighbour misses at least `d` of `J` (`2 d ≤ B`). -/
theorem prof_cost (v : Fin k) (f d : ℝ) (hf : 0 ≤ f)
    (hm : ∀ a, nbH W v a ≠ 0 → d ≤ degL W v - nb W.G (nbL W v) a) (hd : 2 * d ≤ degL W v) :
    ee W.G (fun u => nbH W v u + f * nbL W v u) ≤
        (degH W v - f * (degL W v - 2 * d)) ^ 2 / 4 + f * degH W v * (degL W v - d) +
          f ^ 2 * ee W.G (nbL W v) ∧
    (degH W v ≤ f * (degL W v - 2 * d) →
      ee W.G (fun u => nbH W v u + f * nbL W v u) ≤
        f * degH W v * (degL W v - d) + f ^ 2 * ee W.G (nbL W v)) := by
  set A := nbH W v with hA
  set J := nbL W v with hJ
  set B := degL W v with hB
  set x := degH W v with hx
  have hA0 := nbH_nn W v
  have hJ0 := nbL_nn W v
  let m : Fin k → ℝ := fun a => B - nb W.G J a
  have hmm : ∀ a c, A a ≠ 0 → A c ≠ 0 → W.G.Adj a c → B ≤ m a + m c := by
    intro a c ha hc hac
    have h1 : nb W.G J a + nb W.G J c ≤ B := by
      rw [hB, ← nbL_mass]
      unfold nb
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : J u = 0
      · have hu' : nbL W v u = 0 := hu
        rw [hu, hu']; simp
      by_cases h1 : W.G.Adj a u
      · have h2 : ¬ W.G.Adj c u := fun h2 =>
          W.no_k4 (nbH_supp W ha).1 (nbH_supp W hc).1 (nbL_supp W hu) hac h1 h2
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      · rw [ite_eq_right h1, zero_add]
        split_ifs
        · exact le_rfl
        · exact hJ0 u
    change B ≤ (B - nb W.G J a) + (B - nb W.G J c)
    linarith
  have hTA : TriFreeOn W.G A := W.triFree_nbhd v fun u hu => (nbH_supp W hu).1
  have hw : ∀ g : ℝ, 0 ≤ g → ee W.G A - g * ∑ a, A a * (m a - d) ≤ (x - g * (B - 2 * d)) ^ 2 / 4 := by
    intro g hg
    have := weighted_mantel W.G (z := fun a => m a - d) (f := g) (β := B - 2 * d) hA0 hTA
      (fun a ha => sub_nonneg.mpr (hm a ha)) hg (by linarith)
      (fun a c ha hc hac => by linarith [hmm a c ha hc hac])
    rwa [nbH_mass] at this
  have hcross : ∑ a, A a * nb W.G (fun u => f * J u) a = f * (x * B - ∑ a, A a * m a) := by
    have : ∑ a, A a * m a = x * B - ∑ a, A a * nb W.G J a := by
      rw [hx, ← nbH_mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by change A a * (B - _) = A a * B - _; ring
    simp_rw [nb_smul]
    rw [this, show f * (x * B - (x * B - ∑ a, A a * nb W.G J a)) =
      f * ∑ a, A a * nb W.G J a by ring, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hzs : ∑ a, A a * (m a - d) = (∑ a, A a * m a) - x * d := by
    rw [hx, ← nbH_mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by change A a * _ = _ - A a * d; ring
  have hz0 : 0 ≤ ∑ a, A a * (m a - d) := by
    refine Finset.sum_nonneg fun a _ => ?_
    by_cases ha : A a = 0
    · rw [ha, zero_mul]
    · exact mul_nonneg (hA0 a) (sub_nonneg.mpr (hm a ha))
  have hee := ee_add W.G A (fun u => f * J u)
  rw [ee_smul, hcross] at hee
  rw [hee]
  refine ⟨?_, fun hxf => ?_⟩
  · have := hw f hf
    rw [hzs] at this
    linarith
  · have h0 : ee W.G A - f * ∑ a, A a * (m a - d) ≤ 0 := by
      have hx0 : 0 ≤ x := by rw [hx, ← nbH_mass]; exact Finset.sum_nonneg fun u _ => hA0 u
      rcases (sub_nonneg.mpr hd).eq_or_lt with h | h
      · have := hw f hf
        have hx1 : x = 0 := le_antisymm (by rw [← h, mul_zero] at hxf; exact hxf) hx0
        rw [← h, hx1] at this
        linarith
      · have hg : x / (B - 2 * d) * (B - 2 * d) = x := div_mul_cancel₀ _ h.ne'
        have h1 := hw (x / (B - 2 * d)) (div_nonneg hx0 h.le)
        rw [hg] at h1
        have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mpr hxf) hz0
        linarith
    rw [hzs] at h0
    linarith

/-- The saving `f² (d (B - d) - e(J))` with `d = min σ (B/2)`, for every lower bound `q` of it. -/
theorem highT_pp (hF : W.FailsStrict (cExt : ℝ)) (he : 2 * FVal < eps W) (v : Fin k)
    (hv : ¬ W.deg v < 1 / 2) {σ : ℝ}
    (hσ : ∀ a, nbH W v a ≠ 0 → σ ≤ degL W v - nb W.G (nbL W v) a) (f q : ℝ) (hf0 : 0 ≤ f)
    (hB : 0 < degL W v) (hb : degH W v + f * degL W v ≤ 1 / 2) (hq0 : 0 ≤ q)
    (hq : q ≤ min σ (degL W v / 2) * (degL W v - min σ (degL W v / 2)) - ee W.G (nbL W v))
    (hgap : 0 < FVal * (degH W v + f * degL W v) ^ 2 -
      (eps W / 2 - FVal) * (1 - 2 * (degH W v + f * degL W v)) + f ^ 2 * q) :
    highT W v ≤ eps W / 2 - FVal * (1 - (degH W v + f * degL W v)) ^ 2 + f * GVal W -
      f ^ 2 * q := by
  have hFp : 0 < FVal := Scaled.F_pos
  set B := degL W v with hBd
  set x := degH W v with hx
  set d := min σ (B / 2) with hd
  have hx0 : 0 ≤ x := by rw [hx, ← nbH_mass]; exact Finset.sum_nonneg fun u _ => nbH_nn W v u
  have key : ∀ g : ℝ, 0 ≤ g → g ^ 2 * q ≤ (x + g * B) ^ 2 / 4 -
      ee W.G (fun u => nbH W v u + g * nbL W v u) := by
    intro g hg
    have h1 := (prof_cost W v g d hg (fun a ha => (min_le_left _ _).trans (hσ a ha))
      (by linarith [min_le_right σ (B / 2)])).1
    have h2 := mul_le_mul_of_nonneg_left hq (sq_nonneg g)
    change ee W.G _ ≤ (x - g * (B - 2 * d)) ^ 2 / 4 + g * x * (B - d) + g ^ 2 * _ at h1
    linarith
  have h := highT_path W hF v hv f hf0 hB hb (by
    intro g m hg _ hm _
    have h1 := key g (hf0.trans hg)
    rw [← hm] at h1
    have h2 : f ^ 2 * q ≤ g ^ 2 * q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf0 hg 2) hq0
    have h3 : x + f * B ≤ m := by
      rw [hm]; linarith [mul_le_mul_of_nonneg_right hg hB.le]
    have h4 : 0 ≤ x + f * B := add_nonneg hx0 (mul_nonneg hf0 hB.le)
    have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h3 2) hFp.le
    have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ eps W / 2 - FVal)
    change 0 < FVal * m ^ 2 - (eps W / 2 - FVal) * (1 - 2 * m) + (m ^ 2 / 4 - ee W.G _)
    linarith)
  have := key f hf0
  change highT W v ≤ eps W / 2 - FVal * (1 - (x + f * B)) ^ 2 + f * GVal W -
    ((x + f * B) ^ 2 / 4 - ee W.G _) at h
  linarith

/-- The unbalanced form: `x ≤ f (B - 2 d)`; `e` is any upper bound for `e(J)`. -/
theorem highT_un (hF : W.FailsStrict (cExt : ℝ)) (he : 2 * FVal < eps W) (v : Fin k)
    (hv : ¬ W.deg v < 1 / 2) (d e f : ℝ) (hf0 : 0 ≤ f)
    (hσ : ∀ a, nbH W v a ≠ 0 → d ≤ degL W v - nb W.G (nbL W v) a) (hd : 2 * d ≤ degL W v)
    (heJ : ee W.G (nbL W v) ≤ e) (hB : 0 < degL W v)
    (hb : degH W v + f * degL W v ≤ 1 / 2) (hxf : degH W v ≤ f * (degL W v - 2 * d))
    (hslope : 0 ≤ (eps W / 2 - FVal) * degL W v + (d * (degL W v - d) - e))
    (hgap : 0 < FVal * (degH W v + f * degL W v) ^ 2 -
      (eps W / 2 - FVal) * (1 - 2 * (degH W v + f * degL W v)) +
      ((degH W v + f * degL W v) ^ 2 / 4 - f * degH W v * (degL W v - d) - f ^ 2 * e)) :
    highT W v ≤ eps W / 2 - FVal * (1 - (degH W v + f * degL W v)) ^ 2 + f * GVal W -
      ((degH W v + f * degL W v) ^ 2 / 4 - f * degH W v * (degL W v - d) - f ^ 2 * e) := by
  have hFp : 0 < FVal := Scaled.F_pos
  set B := degL W v with hBd
  set x := degH W v with hx
  have hx0 : 0 ≤ x := by rw [hx, ← nbH_mass]; exact Finset.sum_nonneg fun u _ => nbH_nn W v u
  have key : ∀ g : ℝ, f ≤ g → ee W.G (fun u => nbH W v u + g * nbL W v u) ≤
      g * x * (B - d) + g ^ 2 * e := by
    intro g hg
    have h1 := (prof_cost W v g d (hf0.trans hg) hσ hd).2
      (hxf.trans (mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hd)))
    have h2 := mul_le_mul_of_nonneg_left heJ (sq_nonneg g)
    change ee W.G _ ≤ g * x * (B - d) + g ^ 2 * _ at h1
    linarith
  have h := highT_path W hF v hv f hf0 hB hb (by
    intro g m hg hg1 hm hm2
    have h1 := key g hg
    have hδ : 0 ≤ eps W / 2 - FVal := by linarith
    -- the gap is increasing in `g`
    have h0 : 0 ≤ g - f := sub_nonneg.mpr hg
    have hs : 0 ≤ (eps W / 2 - FVal) * B + (g + f) / 2 * (d * (B - d) - e) := by
      rcases le_total 0 (d * (B - d) - e) with q | q
      · exact add_nonneg (mul_nonneg hδ hB.le) (mul_nonneg (by linarith) q)
      · have : 1 * (d * (B - d) - e) ≤ (g + f) / 2 * (d * (B - d) - e) :=
          mul_le_mul_of_nonpos_right (by linarith) q
        linarith
    have h2 := mul_nonneg h0 hs
    have h3 : 0 ≤ (g - f) * (B - 2 * d) * ((g + f) / 2 * (B - 2 * d) - x) := by
      refine mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr hd)) ?_
      have := mul_le_mul_of_nonneg_right (by linarith : f ≤ (g + f) / 2) (sub_nonneg.mpr hd)
      linarith
    have h4 : 0 ≤ FVal * ((g - f) * B * (2 * x + (g + f) * B)) :=
      mul_nonneg hFp.le (mul_nonneg (mul_nonneg h0 hB.le)
        (add_nonneg (by linarith) (mul_nonneg (by linarith) hB.le)))
    rw [hm] at *
    change 0 < FVal * (x + g * B) ^ 2 - (eps W / 2 - FVal) * (1 - 2 * (x + g * B)) +
      ((x + g * B) ^ 2 / 4 - ee W.G _)
    have e1 : FVal * (x + g * B) ^ 2 - (eps W / 2 - FVal) * (1 - 2 * (x + g * B)) +
        ((x + g * B) ^ 2 / 4 - (g * x * (B - d) + g ^ 2 * e)) =
        (FVal * (x + f * B) ^ 2 - (eps W / 2 - FVal) * (1 - 2 * (x + f * B)) +
          ((x + f * B) ^ 2 / 4 - f * x * (B - d) - f ^ 2 * e)) +
        FVal * ((g - f) * B * (2 * x + (g + f) * B)) +
        2 * ((g - f) * ((eps W / 2 - FVal) * B + (g + f) / 2 * (d * (B - d) - e))) +
        1 / 2 * ((g - f) * (B - 2 * d) * ((g + f) / 2 * (B - 2 * d) - x)) := by ring
    linarith)
  have := key f le_rfl
  change highT W v ≤ eps W / 2 - FVal * (1 - (x + f * B)) ^ 2 + f * GVal W -
    ((x + f * B) ^ 2 / 4 - ee W.G _) at h
  linarith

end DHK4.Shoulder
