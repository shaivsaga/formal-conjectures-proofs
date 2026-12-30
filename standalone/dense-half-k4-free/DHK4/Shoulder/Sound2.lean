module

public import DHK4.Shoulder.Checker2
public import DHK4.Shoulder.Sound
public import DHK4.Shoulder.Saving
public import DHK4.Shoulder.IndAffine

/-! Soundness of checker version 2. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

theorem refute2_sound (m : ℕ) : ∀ (P : Cub) (N : Lin) (Q : Cub), refute2 m P N Q = true →
    ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → N.ev u v ≤ 0 → Q.ev u v ≤ 0 → 0 < P.ev u v := by
  have base : ∀ (P : Cub) (N : Lin) (Q : Cub), ((0 < P.lb ∨ 0 < N.lb) ∨ 0 < Q.lb) →
      ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → N.ev u v ≤ 0 → Q.ev u v ≤ 0 →
      0 < P.ev u v := by
    intro P N Q h u v hu hu1 hv hv1 hN hQ
    rcases h with (h | h) | h
    · exact lt_of_lt_of_le (Int.cast_pos.mpr h) (P.lb_le hu hu1 hv hv1)
    · exact absurd (lt_of_lt_of_le (Int.cast_pos.mpr h) (N.lb_le hu hu1 hv hv1))
        (not_lt.mpr hN)
    · exact absurd (lt_of_lt_of_le (Int.cast_pos.mpr h) (Q.lb_le hu hu1 hv hv1))
        (not_lt.mpr hQ)
  induction m with
  | zero =>
    intro P N Q h
    simp only [refute2, Bool.or_eq_true, decide_eq_true_eq] at h
    exact base P N Q h
  | succ m ih =>
    intro P N Q h u v hu hu1 hv hv1 hN hQ
    simp only [refute2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hl, hr⟩
    · exact base P N Q h u v hu hu1 hv hv1 hN hQ
    rcases le_total u (1 / 2) with hc | hc
    · have := ih _ _ _ hl v (2 * u) hv hv1 (by linarith) (by linarith)
        (by rw [Lin.xl_ev]; linarith) (by rw [Cub.xl_ev]; linarith)
      rw [Cub.xl_ev] at this
      linarith
    · have := ih _ _ _ hr v (2 * u - 1) hv hv1 (by linarith) (by linarith)
        (by rw [Lin.xr_ev]; linarith) (by rw [Cub.xr_ev]; linarith)
      rw [Cub.xr_ev] at this
      linarith

theorem scaleQ_ev {X Yb : ℚ} (hX : (X : ℝ) ≠ 0) (hY : (Yb : ℝ) ≠ 0) (c : Fin 10 → ℚ) (x y : ℝ) :
    evQ (scaleQ X Yb c) (x / X) (y / Yb) = evQ c x y := by
  have eX : (X : ℝ) * (x / X) = x := mul_div_cancel₀ _ hX
  have eY : (Yb : ℝ) * (y / Yb) = y := mul_div_cancel₀ _ hY
  conv_rhs => rw [← eX, ← eY]
  unfold evQ scaleQ
  simp only [Matrix.cons_val]
  push_cast
  ring

theorem cubOK2_sound {fuel S : ℕ} {X Yb A : ℚ} {c q : Fin 10 → ℚ}
    (h : cubOK2 fuel S X Yb A c q = true) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ X) (hy : 0 ≤ y)
    (hy1 : y ≤ Yb) (hA : y ≤ x + A) (hq : evQ q x y ≤ 0) : 0 < evQ c x y := by
  simp only [cubOK2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hX, hY⟩, hS⟩, h⟩ := h
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hY' : (0 : ℝ) < Yb := by exact_mod_cast hY
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hu : 0 ≤ x / X := div_nonneg hx hX'.le
  have hv : 0 ≤ y / Yb := div_nonneg hy hY'.le
  have eX : (X : ℝ) * (x / X) = x := mul_div_cancel₀ _ hX'.ne'
  have eY : (Yb : ℝ) * (y / Yb) = y := mul_div_cancel₀ _ hY'.ne'
  have hfl : ∀ q : ℚ, ((⌊q * S⌋ : ℤ) : ℝ) ≤ q * S := fun q => by
    have := Int.floor_le (q * (S : ℚ))
    exact_mod_cast this
  have h1 := refute2_sound _ _ _ _ h (x / X) (y / Yb) hu ((div_le_one hX').mpr hx1) hv
    ((div_le_one hY').mpr hy1) (by
      unfold Lin.ev
      have a0 := hfl (-A)
      have a1 := mul_le_mul_of_nonneg_right (hfl (-X)) hu
      have a2 := mul_le_mul_of_nonneg_right (hfl Yb) hv
      have e1 : ((-X : ℚ) : ℝ) * S * (x / X) = -x * S := by
        push_cast; linear_combination (-(S : ℝ)) * eX
      have e2 : ((Yb : ℚ) : ℝ) * S * (y / Yb) = y * S := by
        linear_combination (S : ℝ) * eY
      rw [e1] at a1
      rw [e2] at a2
      push_cast at a0 a1 a2 ⊢
      have := mul_nonneg (by linarith : 0 ≤ x + A - y) hS'.le
      linarith) (by
      refine (round_le S _ hu hv).trans ?_
      rw [scaleQ_ev hX'.ne' hY'.ne']
      exact mul_nonpos_of_nonpos_of_nonneg hq hS'.le)
  have h2 := h1.trans_le (round_le S _ hu hv)
  rw [scaleQ_ev hX'.ne' hY'.ne'] at h2
  exact (mul_pos_iff_of_pos_right hS').mp h2

variable {k : ℕ} (W : WeightedK4Free k)

theorem signOK2_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {fuel : ℕ} {M0 Yb pl s r z al be p mu th : ℚ}
    {b : ℝ} (g : Good C) (I : InC W C) (R : Root W C (Yb : ℝ) b) (hs : TauGe W (aVal W + s))
    (hOK : 0 < pl → LowOK W pl) (hM0 : (0 : ℝ) ≤ M0)
    (hM : ∀ v, ¬ W.deg v < 1 / 2 → (M0 : ℝ) ≤ missM W v)
    (h : C.signOK2 fuel M0 Yb pl s r z al be p mu th = true) : False := by
  simp only [Cell.signOK2, Bool.and_eq_true, decide_eq_true_eq, cornerPos2] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpl, hp⟩, hmu⟩, hth⟩, hr⟩, hr2⟩, hXr⟩, hgap⟩, hc⟩ := h
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := hc
  set P := C.par Yb pl s r z al be p mu th with hP
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have hl1 : W.lam < 1 := lt_of_le_of_lt I.h1 g.h'
  have hFp : 0 < FVal := Scaled.F_pos
  have hG := GVal_nonneg W
  have ht : 0 < tVal W := by unfold tVal; linarith
  have hw0 : 0 ≤ W.wMass := g.w.trans I.w0
  have he : 2 * FVal < eps W := lt_of_lt_of_le g.e I.e0
  have hpl' : (0 : ℝ) < pl := by exact_mod_cast hpl
  have hp' : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have hmu' : (0 : ℝ) ≤ mu := by exact_mod_cast hmu
  have hth' : (0 : ℝ) ≤ th := by exact_mod_cast hth
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr2' : (r : ℝ) < 1 / 2 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hr2
    push_cast at this; exact this
  have hgap' := (Rat.cast_lt (K := ℝ)).mpr hgap
  push_cast [FQ_cast] at hgap'
  have hgapW : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * (r : ℝ) ^ 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [I.e1]) (by linarith)) hgap'
  have hcx : (0 : ℝ) < C.e0 / 2 + FVal / 4 := by linarith [g.e]
  have hYb : (0 : ℝ) < Yb := lt_of_lt_of_le R.pos R.le
  have hat := atU_le W I
  have ha0 : (C.h0 : ℝ) - 1 / 2 ≤ aVal W := by unfold aVal; linarith [I.h0]
  have ha1 : aVal W ≤ (C.h1 : ℝ) - 1 / 2 := by unfold aVal; linarith [I.h1]
  have htt : tVal W = 1 - W.lam := rfl
  have hta : tVal W = 1 / 2 - aVal W := by unfold tVal aVal; ring
  -- the constant `q`
  have hq1 : tVal W ≤ (P.q : ℝ) := by
    have h1 : (1 : ℚ) - C.h0 ≤ P.q := le_max_left _ _
    have h1' := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at h1'
    linarith [I.h0]
  have hq2 : eps W / 2 + GVal W + FVal / 4 ≤ (P.q : ℝ) * pl := by
    have h1 : (C.e1 / 2 + C.G1 + FQ / 4) / pl ≤ P.q := le_max_right _ _
    have h2 := (div_le_iff₀ hpl).mp h1
    have h2' := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast [FQ_cast] at h2'
    linarith [I.e1, I.G1]
  have hlow := low_deficit W hl (hOK hpl) hq1 hq2 (z : ℝ)
  have hedge := edge_extra W _ hs
  set RR : ℝ := (eps W + GVal W) / 2 - W.lam * (eps W / 2 - FVal / 4) - aVal W * GVal W -
    pl * DVal W - P.q * GVal W + 2 * z * GVal W - (z : ℝ) ^ 2 * W.lam with hRR
  let E : Fin k → ℝ := fun v =>
    -(mu * (degH W v * missM W v - (aVal W + s) * W.wMass / tVal W)) -
    th * ((degH W v - (W.deg v - 1 / 2)) * (W.deg v - 1 / 2) - RR / tVal W)
  have hE : ∑ v, Sign.high W v * E v ≤ 0 := by
    have e1 : ∑ v, Sign.high W v * E v =
        -(mu * ((∑ v, Sign.high W v * (degH W v * missM W v)) -
          (aVal W + s) * W.wMass / tVal W * ∑ v, Sign.high W v)) -
        th * ((∑ v, Sign.high W v *
          ((degH W v - (W.deg v - 1 / 2)) * (W.deg v - 1 / 2))) -
          RR / tVal W * ∑ v, Sign.high W v) := by
      simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      change Sign.high W v * (-(mu * (degH W v * missM W v -
        (aVal W + s) * W.wMass / tVal W)) - th * ((degH W v - (W.deg v - 1 / 2)) *
        (W.deg v - 1 / 2) - RR / tVal W)) = _
      ring
    rw [e1, Sign.sum_high, div_mul_cancel₀ _ ht.ne', div_mul_cancel₀ _ ht.ne']
    linarith [mul_nonneg hmu' (sub_nonneg.mpr hedge), mul_nonneg hth' (sub_nonneg.mpr hlow)]
  -- bounds at one high vertex
  have hXc : ((P.X : ℚ) : ℝ) = 1 - C.h0 - (C.e0 / 2 + FVal / 4) / Yb := by
    change (((1 - C.h0 - C.cx / Yb : ℚ)) : ℝ) = _
    push_cast [cx_cast]; ring
  have hxX : ∀ v, ¬ W.deg v < 1 / 2 → degH W v ≤ (P.X : ℝ) := by
    intro v hv
    have h1 := R.miss v hv
    rw [cx_cast] at h1
    have h2 : 0 ≤ tVal W - degH W v := sub_nonneg.mpr (degH_le_t W v)
    have h3 := mul_le_mul_of_nonneg_left R.le h2
    have h4 := (div_le_iff₀ hYb).mpr (h1.trans h3)
    rw [hXc]
    linarith [I.h0]
  have hXr' : ((P.X : ℚ) : ℝ) ≤ r := by exact_mod_cast hXr
  refine joint_sign W hl1 al be p (P.J : ℚ) hp' ?_ E
    (fun v => eps W / 2 - FVal * (1 - (r : ℝ)) ^ 2 + (r - degH W v) / degL W v * GVal W) hE
    (fun v hv => (highT_r_le W hF v r hv hr' hr2' hgapW ((hxX v hv).trans hXr')).2) ?_
  · refine TauGe.mono W hs ?_
    change 2 * aVal W - ((C.h1 - 1 / 2 - s : ℚ) : ℝ) ≤ _
    push_cast
    linarith
  intro v hv
  have hx := hxX v hv
  have hB := (highT_r_le W hF v r hv hr' hr2' hgapW (hx.trans hXr')).1
  have hx0 : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
  have hdeg := degH_add_degL W v
  have hBl := degL_le_lam W v
  have hY0 : 0 ≤ W.deg v - 1 / 2 := by linarith
  have hYb1 : W.deg v - 1 / 2 ≤ Yb := (R.exc v).trans R.le
  have hMe : missM W v = aVal W + (degH W v - (W.deg v - 1 / 2)) := missM_eq W v
  dsimp only [E]
  rw [hMe]
  have hBe : degL W v = 1 / 2 - degH W v + (W.deg v - 1 / 2) := by linarith
  have hMv := hM v hv
  have hcut : W.deg v - 1 / 2 ≤ degH W v + ((C.h1 - 1 / 2 - M0 : ℚ) : ℝ) := by
    push_cast; rw [hMe] at hMv; linarith
  have hbud := miss_budget W hs hM v hv
  have hcut2 : evQ (C.cutQ s M0) (degH W v) (W.deg v - 1 / 2) ≤ 0 := by
    have h1 := D1_ge W hl I
    have h2 := mul_le_mul_of_nonneg_right
      (by unfold tVal; linarith [I.h1] : (1 : ℝ) - C.h1 ≤ tVal W) hM0
    rw [hMe] at hbud
    unfold evQ Cell.cutQ
    simp only [Matrix.cons_val]
    push_cast
    linarith
  rw [hBe] at hB ⊢
  set x := degH W v
  set Y := W.deg v - 1 / 2
  -- corner positivity
  have key : ∀ e t G : ℚ, (cubOK2 fuel 100000000000 P.X Yb (C.h1 - 1 / 2 - M0) (coefA P e t G) (C.cutQ s M0) = true ∧
      cubOK2 fuel 100000000000 P.X Yb (C.h1 - 1 / 2 - M0) (coefB P e t G) (C.cutQ s M0) = true) →
      0 < fA P.aU P.pl P.q P.z P.al P.be P.mu P.th (P.cw * P.w) x Y e t G ∧
      0 < fB P.aU P.pl P.q P.z P.al P.be P.mu P.th (P.cw * P.w) P.p P.J P.r x Y e t G := by
    intro e t G h
    have h1 := cubOK2_sound h.1 hx0 hx hY0 hYb1 hcut hcut2
    have h2 := cubOK2_sound h.2 hx0 hx hY0 hYb1 hcut hcut2
    rw [evA] at h1
    rw [evB] at h2
    exact ⟨h1, h2⟩
  have k1 := key _ _ _ c1
  have k2 := key _ _ _ c2
  have k3 := key _ _ _ c3
  have k4 := key _ _ _ c4
  have k5 := key _ _ _ c5
  have k6 := key _ _ _ c6
  have k7 := key _ _ _ c7
  have k8 := key _ _ _ c8
  push_cast at k1 k2 k3 k4 k5 k6 k7 k8
  have ht0 : (1 : ℝ) - C.h1 ≤ tVal W := by rw [htt]; linarith [I.h1]
  have ht1 : tVal W ≤ (1 : ℝ) - C.h0 := by rw [htt]; linarith [I.h0]
  have posA := corners (f := fA P.aU P.pl P.q P.z P.al P.be P.mu P.th (P.cw * P.w) x Y)
    (fun _ _ _ _ _ => by unfold fA; ring) (fun _ _ _ _ _ => by unfold fA; ring)
    (fun _ _ _ _ _ => by unfold fA; ring) I.e0 I.e1 ht0 ht1 I.G0 I.G1
    k1.1 k2.1 k3.1 k4.1 k5.1 k6.1 k7.1 k8.1
  have posB := corners (f := fB P.aU P.pl P.q P.z P.al P.be P.mu P.th (P.cw * P.w) P.p P.J P.r
      x Y)
    (fun _ _ _ _ _ => by unfold fB fA; ring) (fun _ _ _ _ _ => by unfold fB fA; ring)
    (fun _ _ _ _ _ => by unfold fB fA; ring) I.e0 I.e1 ht0 ht1 I.G0 I.G1
    k1.2 k2.2 k3.2 k4.2 k5.2 k6.2 k7.2 k8.2
  -- the true expression dominates `fA`
  let A : ℝ := tVal W * (x * Y - al * x - be * Y) +
    (2 * al * W.wMass + be * (eps W + GVal W)) -
    mu * (tVal W * (x * (aVal W + (x - Y))) - (aVal W + s) * W.wMass) -
    th * (tVal W * ((x - Y) * Y) - RR)
  have hcw : (P.cw : ℝ) * P.w ≤ (2 * al + mu * (C.h0 - 1 / 2 + s) - 2 * th * pl) * W.wMass := by
    have e1 : ((P.cw : ℚ) : ℝ) = 2 * al + mu * (C.h0 - 1 / 2 + s) - 2 * th * pl := by
      change ((2 * al + mu * (C.h0 - 1 / 2 + s) - 2 * th * pl : ℚ) : ℝ) = _
      push_cast; ring
    have e2 : P.w = if 0 ≤ P.cw then C.w0 else C.w1 := rfl
    rw [e2, ← e1]
    split_ifs with q
    · exact mul_le_mul_of_nonneg_left I.w0 (by exact_mod_cast q)
    · have q' : ((P.cw : ℚ) : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp q).le
      linarith [mul_le_mul_of_nonneg_left I.w1 (neg_nonneg.mpr q')]
  have hAge : fA P.aU P.pl P.q P.z P.al P.be P.mu P.th (P.cw * P.w) x Y (eps W) (tVal W)
      (GVal W) ≤ A := by
    have d1 := mul_nonneg (mul_nonneg hmu' hx0) (sub_nonneg.mpr hat)
    have d2 := mul_nonneg (mul_nonneg hth' hpl'.le) (sub_nonneg.mpr hat)
    have d3 := mul_nonneg (mul_nonneg hmu' hw0) (sub_nonneg.mpr ha0)
    have hD := D_formula W hl
    have hlam : W.lam = 1 - tVal W := by rw [htt]; ring
    have haa : aVal W = 1 / 2 - tVal W := by rw [hta]; ring
    have hid : A = (2 * al + mu * (C.h0 - 1 / 2 + s) - 2 * th * pl) * W.wMass +
        be * (eps W + GVal W) + th * ((eps W + GVal W) / 2 -
          (1 - tVal W) * (eps W / 2 - FVal / 4) - ((1 - tVal W) - 1 / 2) * GVal W -
          pl * (C.atU - eps W - GVal W) - P.q * GVal W + 2 * z * GVal W -
          (z : ℝ) ^ 2 * (1 - tVal W)) -
        (al * tVal W + mu * C.atU) * x - be * tVal W * Y - mu * tVal W * x ^ 2 +
        (1 + mu - th) * tVal W * (x * Y) + th * tVal W * Y ^ 2 +
        mu * x * (C.atU - aVal W * tVal W) + th * pl * (C.atU - aVal W * tVal W) +
        mu * W.wMass * (aVal W - (C.h0 - 1 / 2)) := by
      change tVal W * (x * Y - al * x - be * Y) +
        (2 * al * W.wMass + be * (eps W + GVal W)) -
        mu * (tVal W * (x * (aVal W + (x - Y))) - (aVal W + s) * W.wMass) -
        th * (tVal W * ((x - Y) * Y) - RR) = _
      rw [hRR, hD, hlam]
      rw [haa]
      ring
    rw [hid]
    change (P.cw : ℝ) * P.w + be * (eps W + GVal W) + th * ((eps W + GVal W) / 2 -
          (1 - tVal W) * (eps W / 2 - FVal / 4) - ((1 - tVal W) - 1 / 2) * GVal W -
          pl * (C.atU - eps W - GVal W) - P.q * GVal W + 2 * z * GVal W -
          (z : ℝ) ^ 2 * (1 - tVal W)) -
        (al * tVal W + mu * C.atU) * x - be * tVal W * Y - mu * tVal W * x ^ 2 +
        (1 + mu - th) * tVal W * (x * Y) + th * tVal W * Y ^ 2 ≤ _
    linarith
  have hApos : 0 < A := lt_of_lt_of_le posA hAge
  have hBpos : 0 < A * (1 / 2 - x + Y) - tVal W * (1 + p * Y * (2 * (x - Y) + P.J)) *
      ((eps W / 2 - FVal * (1 - (r : ℝ)) ^ 2) * (1 / 2 - x + Y) + GVal W * (r - x)) := by
    have h1 := mul_le_mul_of_nonneg_right hAge hB.le
    refine lt_of_lt_of_le posB ?_
    change fA P.aU P.pl P.q P.z P.al P.be P.mu P.th (P.cw * P.w) x Y (eps W) (tVal W)
      (GVal W) * (1 / 2 - x + Y) - _ ≤ _
    exact sub_le_sub_right h1 _
  have eA : x * Y - al * x - be * Y + (2 * al * W.wMass + be * (eps W + GVal W)) / tVal W +
      (-(mu * (x * (aVal W + (x - Y)) - (aVal W + s) * W.wMass / tVal W)) -
        th * ((x - Y) * Y - RR / tVal W)) = A / tVal W := by
    change _ = (tVal W * (x * Y - al * x - be * Y) +
      (2 * al * W.wMass + be * (eps W + GVal W)) -
      mu * (tVal W * (x * (aVal W + (x - Y))) - (aVal W + s) * W.wMass) -
      th * (tVal W * ((x - Y) * Y) - RR)) / tVal W
    field_simp
    ring
  rw [eA]
  refine ⟨div_pos hApos ht, ?_⟩
  have h2 := div_pos hBpos (mul_pos ht hB)
  have e3 : ∀ c K BB : ℝ, BB ≠ 0 → A / tVal W - c * (K + (r - x) / BB * GVal W) =
      (A * BB - tVal W * c * (K * BB + GVal W * (r - x))) / (tVal W * BB) := by
    intro c K BB hBB
    field_simp
  rw [e3 _ _ _ hB.ne']
  exact h2

end DHK4.Shoulder
