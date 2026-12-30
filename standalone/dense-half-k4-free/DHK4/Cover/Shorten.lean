module

public import DHK4.Shoulder.LowDeficit
public import DHK4.Cover.Saving
public import DHK4.Profile.PhiNonpos
public import Mathlib.Topology.Order.IntermediateValue

/-! # Rational shortening of a neighbourhood half, UPPER_PROOF (8) -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free DHK4.Cover.Parts DHK4.Shoulder DHK4.Cover.Walk
open scoped BigOperators

/-- The rational choice of `y`. -/
theorem short_choice {P D1 η B d y : ℝ} (hP : 0 ≤ P) (hD : 0 < D1) (hη : 0 < η) (hB : 0 < B) (hd : 0 ≤ d)
    (hy : y = if d = 0 then 0 else P * d ^ 2 / (((1 + η) ^ 2 / (4 * η)) * D1 * B ^ 2 + (1 + η) * P * d)) :
    0 ≤ y ∧ y ≤ d ∧ ∀ q, q ≤ y → D1 * q ≤ ((d - q) / B) ^ 2 * P := by
  have main : 0 ≤ y ∧ y ≤ d ∧ D1 * y ≤ ((d - y) / B) ^ 2 * P := by
    by_cases h0 : d = 0
    · rw [ite_eq_left h0] at hy
      rw [hy, h0]; exact ⟨le_rfl, le_rfl, by simp⟩
    rw [ite_eq_right h0] at hy
    have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm h0)
    obtain ⟨v, hv⟩ : ∃ v, v = D1 * B ^ 2 := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = P * d := ⟨_, rfl⟩
    have hv0 : 0 < v := hv ▸ by positivity
    have hw0 : 0 ≤ w := hw ▸ mul_nonneg hP hd
    obtain ⟨L, hL⟩ : ∃ L, L = ((1 + η) ^ 2 / (4 * η)) * v + (1 + η) * w := ⟨_, rfl⟩
    have hL1 : 0 < ((1 + η) ^ 2 / (4 * η)) * v := by positivity
    have hLw : w ≤ L := by rw [hL]; linarith [mul_nonneg hη.le hw0]
    have hL0 : 0 < L := by rw [hL]; linarith [mul_nonneg hη.le hw0]
    have hyL : y = w * d / L := by rw [hy, hL, hv, hw]; congr 1 <;> ring
    have hsq : v * L ≤ (L - w) ^ 2 := by
      have : (L - w) ^ 2 - v * L = (η * w - (1 - η ^ 2) * v / (4 * η)) ^ 2 := by
        rw [hL]; field_simp; ring
      linarith [sq_nonneg (η * w - (1 - η ^ 2) * v / (4 * η))]
    refine ⟨by rw [hyL]; positivity, by rw [hyL, div_le_iff₀ hL0]; nlinarith, ?_⟩
    have e1 : ((d - y) / B) ^ 2 * P = w * d / (L ^ 2 * B ^ 2) * (L - w) ^ 2 := by
      rw [hyL, hw]; field_simp
    have e2 : D1 * y = w * d / (L ^ 2 * B ^ 2) * (v * L) := by rw [hyL, hv]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  obtain ⟨a, b, c⟩ := main
  refine ⟨a, b, fun q hq => ?_⟩
  have h1 : (d - y) / B ≤ (d - q) / B := div_le_div_of_nonneg_right (by linarith) hB.le
  have h2 := pow_le_pow_left₀ (div_nonneg (by linarith) hB.le) h1 2
  have h3 := mul_le_mul_of_nonneg_right h2 hP
  have h4 := mul_le_mul_of_nonneg_left hq hD.le
  linarith

theorem shorten : ShortenSpec := by
  intro k W B r D1 η Ps v hF hI hv xv Bv F d' y hr hr2 hxr hgap hD1 hED hη hPs hsav
  have eF : F = FVal := rfl
  have exv : xv = degH W v := rfl
  have eBv : Bv = degL W v := rfl
  have ed : d' = r - xv := rfl
  have ey : y = if d' = 0 then 0 else Ps * d' ^ 2 / (((1 + η) ^ 2 / (4 * η)) * D1 * Bv ^ 2 + (1 + η) * Ps * d') := rfl
  clear_value y d' F
  rw [eF] at hgap hED ⊢
  have hFp : 0 < FVal := Scaled.F_pos
  have hE := hI.e_hi
  have hdeg := degH_add_degL W v
  have hv' := not_lt.mp hv
  rw [← exv, ← eBv] at hdeg
  have hB : 0 < Bv := by linarith
  obtain ⟨hy0, hyd, hyq⟩ := short_choice hPs hD1 hη hB (by linarith : 0 ≤ d') ey
  -- the shortened neighbourhood profile
  let X : ℝ → Fin k → ℝ := fun f u => Hv W v u + f * Jv W v u
  have hXm : ∀ f, ∑ u, X f u = xv + f * Bv := fun f => by
    simp only [X]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Hv_mass, Jv_mass]
  have hXs : ∀ f, 0 ≤ f → f ≤ 1 → f ^ 2 * Ps ≤ (xv + f * Bv) ^ 2 / 4 - ee W.G (X f) := fun f h0 h1 => by
    have h := hsav f h0 h1; rwa [Pf_eq] at h
  have hXb : ∀ f, 0 ≤ f → f ≤ 1 → ∀ u, 0 ≤ X f u ∧ X f u ≤ W.w u := fun f h0 h1 u => by
    have g1 := Hv_nn W v u; have g2 := Jv_nn W v u
    refine ⟨add_nonneg g1 (mul_nonneg h0 g2), ?_⟩
    have g3 := mul_le_of_le_one_left g2 h1
    have g4 : Hv W v u + Jv W v u ≤ W.w u := by
      have := split W u; have := lo_nn W u; have := hi_nn W u
      unfold Hv Jv loc; split_ifs <;> linarith
    simp only [X]; linarith
  obtain ⟨f0, hf0⟩ : ∃ f0, f0 = (d' - y) / Bv := ⟨_, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (1 / 2 - xv) / Bv := ⟨_, rfl⟩
  have hf0B : f0 * Bv = d' - y := hf0 ▸ div_mul_cancel₀ _ hB.ne'
  have hf1B : f1 * Bv = 1 / 2 - xv := hf1 ▸ div_mul_cancel₀ _ hB.ne'
  have f00 : 0 ≤ f0 := hf0 ▸ div_nonneg (by linarith) hB.le
  have f11 : f1 ≤ 1 := hf1 ▸ (div_le_one hB).mpr (by linarith)
  have f01 : f0 ≤ f1 := by rw [hf0, hf1]; exact div_le_div_of_nonneg_right (by linarith) hB.le
  have hb2 : ∀ f, f ≤ f1 → xv + f * Bv ≤ 1 / 2 := fun f h => by
    have := mul_le_mul_of_nonneg_right h hB.le; linarith
  have hden : W.density = 1 / 2 + eps W := by unfold eps; ring
  have h4c : 4 * (cExt : ℝ) = FVal + 1 / 4 := by unfold FVal; ring
  -- the two costs cannot both exceed the target on the path
  have hgapf : ∀ f, f0 ≤ f → f ≤ f1 →
      0 ≤ FVal * (1 - (xv + f * Bv)) ^ 2 - (1 - 2 * (xv + f * Bv)) * eps W / 2
        + ((xv + f * Bv) ^ 2 / 4 - ee W.G (X f)) := by
    intro f h0 h1
    have hs := hXs f (f00.trans h0) (h1.trans f11)
    have hs0 : 0 ≤ f ^ 2 * Ps := mul_nonneg (sq_nonneg f) hPs
    have hb := hb2 f h1
    have hg : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : eps W / 2 - FVal ≤ B.E / 2 - FVal)
        (by linarith : 0 ≤ 1 - 2 * r)
      linarith
    rcases le_or_gt r (xv + f * Bv) with h | h
    · set b := xv + f * Bv
      have g1 : FVal * r ^ 2 ≤ FVal * b ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2) hFp.le
      have g2 : (eps W / 2 - FVal) * (1 - 2 * b) ≤ FVal * b ^ 2 := by
        rcases le_total (eps W / 2 - FVal) 0 with g | g
        · have := mul_nonpos_of_nonpos_of_nonneg g (by linarith : 0 ≤ 1 - 2 * b)
          have := mul_nonneg hFp.le (sq_nonneg b); linarith
        · have := mul_le_mul_of_nonneg_left (by linarith : 1 - 2 * b ≤ 1 - 2 * r) g
          linarith
      linarith
    · obtain ⟨q, hq⟩ : ∃ q, q = d' - f * Bv := ⟨_, rfl⟩
      have hbq : xv + f * Bv = r - q := by rw [hq, ed]; ring
      have hq0 : 0 < q := by linarith
      have hqy : q ≤ y := by
        have := mul_le_mul_of_nonneg_right h0 hB.le; linarith
      have hfq : (d' - q) / Bv = f := by rw [hq]; field_simp; ring
      have g1 := hyq q hqy
      rw [hfq] at g1
      have g2 := mul_le_mul_of_nonneg_right (by linarith : eps W - 2 * FVal * (1 - r) ≤ D1) hq0.le
      have g3 := mul_nonneg hFp.le (sq_nonneg q)
      rw [hbq] at hs ⊢
      linarith
  have halt : ∀ f, f0 ≤ f → f ≤ f1 → _ := fun f h0 h1 =>
    Scaled.alternative W (X f) hF (hXb f (f00.trans h0) (h1.trans f11)) (by rw [hXm]; exact hb2 f h1)
  -- the first alternative at `f0`
  have hfirst : 4 * (cExt : ℝ) * (1 - ∑ u, X f0 u) ^ 2 <
      W.density / 2 - (∑ u, X f0 u * W.deg u) + ee W.G (X f0) := by
    by_contra hn
    have h2 := (halt f0 le_rfl f01).resolve_left hn
    have c1 : Continuous fun f => ∑ u, X f u := by simp only [X]; fun_prop
    have c2 : Continuous fun f => ∑ u, X f u * W.deg u := by simp only [X]; fun_prop
    have c3 : Continuous fun f => ee W.G (X f) := continuous_ee W.G X fun u => by simp only [X]; fun_prop
    have hman : ee W.G (X f1) ≤ 1 / 16 := by
      have h := mantel W.G (fun u => (hXb f1 (f00.trans f01) f11 u).1) (W.triFree_nbhd v fun u hu => by
        by_contra ha
        exact hu (by simp only [X, Hv, Jv, loc, ha, ite_false, mul_zero, add_zero]))
      rw [hXm, hf1B] at h; linarith
    have hc16 : (1 : ℝ) / 16 < (cExt : ℝ) := by norm_num [cExt]
    have h1 := (halt f1 f01 le_rfl).resolve_right (by
      rw [hXm, hf1B]; intro h; linarith)
    obtain ⟨f, hf, ha, hb⟩ := (isPreconnected_Icc (a := f0) (b := f1)) _ _
      (isOpen_lt (continuous_const.mul ((continuous_const.sub c1).pow 2)) ((continuous_const.sub c2).add c3))
      (isOpen_lt (continuous_const.mul ((continuous_const.sub c1).pow 2))
        ((((continuous_const.sub (continuous_const.mul c1)).pow 2).mul_const W.density).div_const 2 |>.add
          ((continuous_const.sub (continuous_const.mul c1)).mul c2) |>.add c3))
      (fun f hf => halt f hf.1 hf.2) ⟨f1, ⟨f01, le_rfl⟩, h1⟩ ⟨f0, ⟨le_rfl, f01⟩, h2⟩
    have g := hgapf f hf.1 hf.2
    have hbb := hb2 f hf.2
    have ha : 4 * (cExt : ℝ) * (1 - ∑ u, X f u) ^ 2 <
      W.density / 2 - (∑ u, X f u * W.deg u) + ee W.G (X f) := ha
    have hb : 4 * (cExt : ℝ) * (1 - ∑ u, X f u) ^ 2 < (1 - 2 * ∑ u, X f u) ^ 2 * W.density / 2 +
      (1 - 2 * ∑ u, X f u) * (∑ u, X f u * W.deg u) + ee W.G (X f) := hb
    rw [hXm, h4c, hden] at ha hb
    set b := xv + f * Bv
    have ha' := mul_le_mul_of_nonneg_left ha.le (by linarith : 0 ≤ 1 - 2 * b)
    have h5 : (2 - 2 * b) * (FVal * (1 - b) ^ 2 - (1 - 2 * b) * eps W / 2 + (b ^ 2 / 4 - ee W.G (X f))) < 0 := by
      linarith
    have h6 := mul_nonneg (by linarith : 0 ≤ 2 - 2 * b) g
    linarith
  have hre := Scaled.rearrange W (X f0) hfirst
  have hs := hXs f0 f00 (f01.trans f11)
  have hT : ∑ u, X f0 u * (W.deg u - 1 / 2) = highT W v - f0 * nb W.G (gapP W) v := by
    rw [DHK4.Profile.highT_nb, ← nb_smul, ← nb_sub]
    unfold nb
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [X, Hv, Jv, loc, gapP]
    split_ifs <;> ring
  rw [hT, hXm, hf0B] at hre
  rw [hf0B] at hs
  have hgG : nb W.G (gapP W) v ≤ GVal W := by
    rw [← gapP_sum]; exact nb_le_mass W.G (gapP_nn W) v
  have h1 := mul_le_mul_of_nonneg_left hgG f00
  have h2 := hyq y le_rfl
  rw [← hf0] at h2
  have h3 := mul_le_mul_of_nonneg_right (by linarith : eps W - 2 * FVal * (1 - r) ≤ D1) hy0
  have h4 := mul_nonneg hFp.le (sq_nonneg y)
  have e1 : f0 * GVal W = GVal W * d' / Bv - GVal W / Bv * y := by rw [hf0]; ring
  have e2 : xv + (d' - y) = r - y := by rw [ed]; ring
  rw [e2] at hre hs
  change highT W v ≤ _
  linarith

end DHK4.Cover
