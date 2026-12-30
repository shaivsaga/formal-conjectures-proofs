module

public import DHK4.Shoulder.SoundB
public import DHK4.GlobalBlueprint

/-! The checker is sound, and a checked certificate gives a `DHK4.Rect`. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- First test expression, with every parameter real. -/
noncomputable def fA (aU pl q z al be mu th cwt x Y e t G : ℝ) : ℝ :=
  cwt + be * (e + G) + th * ((e + G) / 2 - (1 - t) * (e / 2 - FVal / 4) -
      ((1 - t) - 1 / 2) * G - pl * (aU - e - G) - q * G + 2 * z * G - z ^ 2 * (1 - t)) -
    (al * t + mu * aU) * x - be * t * Y - mu * t * x ^ 2 + (1 + mu - th) * t * (x * Y) +
    th * t * Y ^ 2

/-- Second test expression. -/
noncomputable def fB (aU pl q z al be mu th cwt p J r x Y e t G : ℝ) : ℝ :=
  fA aU pl q z al be mu th cwt x Y e t G * (1 / 2 - x + Y) -
    t * (1 + p * Y * (2 * (x - Y) + J)) *
      ((e / 2 - FVal * (1 - r) ^ 2) * (1 / 2 - x + Y) + G * (r - x))

theorem evA (P : Par) (e t G : ℚ) (x Y : ℝ) : evQ (coefA P e t G) x Y =
    fA P.aU P.pl P.q P.z P.al P.be P.mu P.th (P.cw * P.w) x Y e t G := by
  unfold evQ coefA fA
  simp only [Matrix.cons_val]
  push_cast [FQ_cast]
  ring

theorem evB (P : Par) (e t G : ℚ) (x Y : ℝ) : evQ (coefB P e t G) x Y =
    fB P.aU P.pl P.q P.z P.al P.be P.mu P.th (P.cw * P.w) P.p P.J P.r x Y e t G := by
  unfold evQ coefB coefA fB fA
  simp only [Matrix.cons_val]
  push_cast [FQ_cast]
  ring

theorem signOK_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {Yb pl s r z al be p mu th : ℚ}
    {b : ℝ} (g : Good C) (I : InC W C) (R : Root W C (Yb : ℝ) b) (hs : TauGe W (aVal W + s))
    (hOK : 0 < pl → LowOK W pl) (h : C.signOK Yb pl s r z al be p mu th = true) : False := by
  simp only [Cell.signOK, Bool.and_eq_true, decide_eq_true_eq, cornerPos] at h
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
  have hM : missM W v = aVal W + (degH W v - (W.deg v - 1 / 2)) := by
    unfold missM aVal; linarith
  dsimp only [E]
  rw [hM]
  have hBe : degL W v = 1 / 2 - degH W v + (W.deg v - 1 / 2) := by linarith
  have hcut : W.deg v - 1 / 2 ≤ degH W v + ((C.h1 - 1 / 2 : ℚ) : ℝ) := by
    push_cast; linarith
  rw [hBe] at hB ⊢
  set x := degH W v
  set Y := W.deg v - 1 / 2
  -- corner positivity
  have key : ∀ e t G : ℚ, (cubOK 13 10000000000 P.X Yb (C.h1 - 1 / 2) (coefA P e t G) = true ∧
      cubOK 13 10000000000 P.X Yb (C.h1 - 1 / 2) (coefB P e t G) = true) →
      0 < fA P.aU P.pl P.q P.z P.al P.be P.mu P.th (P.cw * P.w) x Y e t G ∧
      0 < fB P.aU P.pl P.q P.z P.al P.be P.mu P.th (P.cw * P.w) P.p P.J P.r x Y e t G := by
    intro e t G h
    have h1 := cubOK_sound h.1 hx0 hx hY0 hYb1 hcut
    have h2 := cubOK_sound h.2 hx0 hx hY0 hYb1 hcut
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

/-- The checker is sound. -/
theorem check_sound (hF : W.FailsStrict (cExt : ℝ)) (hl1 : W.lam < 1) :
    ∀ (T : Cert) (C : Cell), check T C = true → InC W C → False := by
  intro T
  induction T with
  | se m l r hl hr =>
    intro C h I
    simp only [check, Bool.and_eq_true] at h
    rcases le_total (eps W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with e1 := q }
    · exact hr _ h.2 { I with e0 := q }
  | sh m l r hl hr =>
    intro C h I
    simp only [check, Bool.and_eq_true] at h
    rcases le_total W.lam (val m : ℚ) with q | q
    · exact hl _ h.1 { I with h1 := q }
    · exact hr _ h.2 { I with h0 := q }
  | sG m l r hl hr =>
    intro C h I
    simp only [check, Bool.and_eq_true] at h
    rcases le_total (GVal W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with G1 := q }
    · exact hr _ h.2 { I with G0 := q }
  | sw m l r hl hr =>
    intro C h I
    simp only [check, Bool.and_eq_true] at h
    rcases le_total W.wMass (val m : ℚ) with q | q
    · exact hl _ h.1 { I with w1 := q }
    · exact hr _ h.2 { I with w0 := q }
  | dC =>
    intro C h I
    have h' := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true h)
    push_cast at h'
    have h1 := w_clique W
    have h2 : tVal W ^ 2 ≤ (1 - (C.h0 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by unfold tVal; linarith) (by unfold tVal; linarith [I.h0]) 2
    linarith [I.w0]
  | dD =>
    intro C h I
    have h' : ((C.D1 : ℚ) : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h
    have hat := atU_le W I
    -- `D ≥ 0` without assuming `lam > 1/2` would need care; use the direct double count
    have hD : 0 ≤ aVal W * tVal W + 2 * W.wMass - eps W - GVal W := by
      have h1 : ∑ v, lo W v * missDelta W v = W.lam * tVal W - W.vMass := by
        have : ∑ v, lo W v * missDelta W v = ∑ v, (lo W v * tVal W - lo W v * degH W v) :=
          Finset.sum_congr rfl fun v _ => by unfold missDelta; ring
        rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, lo_sum]
        have h2 := cross W
        simp_rw [hi_nb] at h2
        rw [h2]
      have h2 : 0 ≤ ∑ v, lo W v * missDelta W v :=
        Finset.sum_nonneg fun v _ => mul_nonneg (lo_nn W v) (missDelta_nn W v)
      have h3 := density_parts W
      have h4 := deficit W
      rw [h1] at h2
      unfold aVal tVal eps
      unfold tVal at h2
      linarith
    unfold Cell.D1 at h'
    push_cast at h'
    linarith [I.e0, I.G0, I.w1]
  | dY Yb =>
    intro C h I
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨g, b, R⟩ := rootOK_sound W hF h.1 I
    have h' := (Rat.cast_lt (K := ℝ)).mpr h.2
    push_cast at h'
    have ht : tVal W ≤ 1 - C.h0 := by unfold tVal; linarith [I.h0]
    have h1 := mul_le_mul ht R.le R.pos.le (by linarith [g.h', I.h0, I.h1] : (0 : ℝ) ≤ 1 - C.h0)
    linarith [R.Z, I.e0, I.G0]
  | dL Yb ps =>
    intro C h I
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨g, b, R⟩ := rootOK_sound W hF h1 I
    have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
    have hv := chain_sound W hF g I R rfl ps 0 (inv_zero W _) h2
    have h2' : (0 : ℝ) < (C.chain (C.kap (val Yb)) 0 ps : ℚ) := by exact_mod_cast h2
    have h3' := (Rat.cast_lt (K := ℝ)).mpr h3
    push_cast at h3'
    have hlr := low_root W hl (hv.ok h2').2
    have hcx : (0 : ℝ) < C.e0 / 2 + FVal / 4 := by
      linarith [g.e, (Scaled.F_pos : 0 < FVal)]
    have hκ : (0 : ℝ) ≤ (C.kap (val Yb) : ℚ) := by
      unfold Cell.kap
      rw [Rat.cast_div, cx_cast]
      exact div_nonneg (R.pos.le.trans R.le) hcx.le
    have h4 := mul_le_mul_of_nonneg_left (D1_ge W hl I) (mul_nonneg h2'.le hκ)
    have h5 := mul_le_mul_of_nonneg_left I.h0 h2'.le
    linarith [I.G1]
  | sg Yb ps kd s i r z al be p mu th =>
    intro C h I
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨g, b, R⟩ := rootOK_sound W hF h1 I
    refine signOK_sound W hF g I R (sOK_sound W hF g I h2) (fun hpos => ?_) h3
    exact ((chain_sound W hF g I R rfl ps 0 (inv_zero W _) hpos).ok (by exact_mod_cast hpos)).1

/-- The starting box over a density and `lam` rectangle (units `10^-6`, density is `1/2 + eps`). -/
def rootCell (e0 e1 h0 h1 : ℤ) : Cell :=
  ⟨val e0, val e1, val h0, val h1, 0, (1 - val h0) / 2 - val e0, 0, (1 - val h0) ^ 2 / 3⟩

/-- A checked certificate closes its rectangle. -/
theorem rect_of_check (T : Cert) (e0 e1 h0 h1 : ℤ)
    (hg : 2 * FQ < val e0 ∧ 1 / 2 < val h0 ∧ val h1 < 1)
    (h : check T (rootCell e0 e1 h0 h1) = true) :
    Rect (1 / 2 + val e0) (1 / 2 + val e1) (val h0) (val h1) := by
  intro k W hF a0 a1 b0 b1
  obtain ⟨g1, g2, g3⟩ := hg
  have g1' := (Rat.cast_lt (K := ℝ)).mpr g1
  have g2' := (Rat.cast_lt (K := ℝ)).mpr g2
  have g3' := (Rat.cast_lt (K := ℝ)).mpr g3
  push_cast [FQ_cast] at g1' g2' g3' a0 a1
  have he0 : ((val e0 : ℚ) : ℝ) ≤ eps W := by unfold eps; linarith
  have hl : 1 / 2 < W.lam := by linarith
  have hl1 : W.lam < 1 := by linarith
  have ht : 0 < tVal W := by unfold tVal; linarith
  have ht1 : tVal W ≤ 1 - (val h0 : ℚ) := by unfold tVal; linarith
  refine check_sound W hF hl1 T _ h ⟨he0, ?_, b0, b1, ?_, ?_, ?_, ?_⟩
  · change _ ≤ ((val e1 : ℚ) : ℝ)
    unfold eps; linarith
  · change ((0 : ℚ) : ℝ) ≤ _
    rw [Rat.cast_zero]; exact GVal_nonneg W
  · obtain ⟨b, hb, h1, h2, -⟩ := root_bounds W hF hl hl1 (lt_of_lt_of_le g1' he0)
    have h3 : 0 ≤ GVal W / W.lam := div_nonneg (GVal_nonneg W) (by linarith)
    have h4 : 0 ≤ (eps W / 2 + FVal / 4) / b :=
      div_nonneg (by linarith [(Scaled.F_pos : 0 < FVal)]) hb.le
    have h5 := mul_le_mul ht1 (by linarith : b ≤ 1 / 2) hb.le (by linarith)
    change _ ≤ (((1 - val h0) / 2 - val e0 : ℚ) : ℝ)
    push_cast
    linarith
  · change ((0 : ℚ) : ℝ) ≤ _
    rw [Rat.cast_zero, ← hi_edges]; exact ee_nonneg W.G (hi_nn W)
  · change _ ≤ (((1 - val h0) ^ 2 / 3 : ℚ) : ℝ)
    push_cast
    linarith [w_clique W, pow_le_pow_left₀ ht.le ht1 2]

end DHK4.Shoulder
