module

public import DHK4.Shoulder.Sign4

/-! Checker version 4 is sound, and a checked certificate gives a `DHK4.Rect`. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

set_option maxHeartbeats 2000000 in
theorem sign4_sound (hF : W.FailsStrict (cExt : ℝ)) {I : IC} {S : SP} {mp : MP} {opts : List Opt} {T0 T : Tr}
    {b : ℝ} (g : Good I.cell) (I' : InC W I.cell) (R : Root W I.cell ((val S.Yb : ℚ) : ℝ) b)
    (hs : TauGe W (aVal W + (S.s : ℝ) / 1000000)) (hOK : 0 < S.pl → LowOK W ((S.pl : ℝ) / 1000000))
    (hM0 : (0 : ℝ) ≤ (S.M0 : ℝ) / 1000000) (hM : ∀ v, (S.M0 : ℝ) / 1000000 ≤ missM W v)
    (hr0 : ∀ v, ee W.G (nbL W v) ≤ (S.r0 : ℝ) / 1000000 * degL W v / 2)
    (havg : ∀ v, ∑ u, nbL W v u * nb W.G (nbL W v) u ≤ (S.r0 : ℝ) / 1000000 * degL W v)
    (hr1 : (S.r0 : ℝ) / 1000000 < 1)
    (hsc : S.scalOK I = true) (hpo : S.polyOK4 I mp opts T0 T = true) : False := by
  simp only [SP.scalOK, Bool.and_eq_true, decide_eq_true_eq] at hsc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpl, hYb⟩, hX⟩, hp⟩, hmu⟩, hth⟩, hXc⟩, hq1⟩, hq2⟩, haU⟩, hM1⟩ := hsc
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I'.h0
  have hl1 : W.lam < 1 := lt_of_le_of_lt I'.h1 g.h'
  have hFp : 0 < FVal := Scaled.F_pos
  have hG := GVal_nonneg W
  have ht : 0 < tVal W := by unfold tVal; linarith
  have hw0 : 0 ≤ W.wMass := g.w.trans I'.w0
  have he : 2 * FVal < eps W := lt_of_lt_of_le g.e I'.e0
  have hX' : (0 : ℝ) < S.X := by exact_mod_cast hX
  have hYb' : (0 : ℝ) < S.Yb := by exact_mod_cast hYb
  have haU' := (Rat.cast_le (K := ℝ)).mpr haU
  push_cast at haU'
  have hat := atU_le W I'
  have hXc' := (Rat.cast_le (K := ℝ)).mpr hXc
  have hq1' := (Rat.cast_le (K := ℝ)).mpr hq1
  have hq2' := (Rat.cast_le (K := ℝ)).mpr hq2
  push_cast [FQ_cast, cx_cast, val_real] at hXc' hq1' hq2'
  -- real multipliers
  obtain ⟨al, hal⟩ : ∃ r : ℝ, r = (S.al : ℝ) / 1000000 := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ r : ℝ, r = (S.be : ℝ) / 1000000 := ⟨_, rfl⟩
  obtain ⟨p, hpd⟩ : ∃ r : ℝ, r = (S.p : ℝ) / 1000000 := ⟨_, rfl⟩
  obtain ⟨mu, hmd⟩ : ∃ r : ℝ, r = (S.mu : ℝ) / 1000000 := ⟨_, rfl⟩
  obtain ⟨th, htd⟩ : ∃ r : ℝ, r = (S.th : ℝ) / 1000000 := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ r : ℝ, r = (S.z : ℝ) / 1000000 := ⟨_, rfl⟩
  obtain ⟨pl, hpld⟩ : ∃ r : ℝ, r = (S.pl : ℝ) / 1000000 := ⟨_, rfl⟩
  obtain ⟨Pq, hqd⟩ : ∃ r : ℝ, r = (S.q : ℝ) / 1000000 := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ r : ℝ, r = (S.s : ℝ) / 1000000 := ⟨_, rfl⟩
  obtain ⟨aU, haUd⟩ : ∃ r : ℝ, r = (S.aU : ℝ) / 1000000000000 := ⟨_, rfl⟩
  have hp' : 0 ≤ p := by rw [hpd]; exact div_nonneg (by exact_mod_cast hp) (by norm_num)
  have hmu' : 0 ≤ mu := by rw [hmd]; exact div_nonneg (by exact_mod_cast hmu) (by norm_num)
  have hth' : 0 ≤ th := by rw [htd]; exact div_nonneg (by exact_mod_cast hth) (by norm_num)
  have hpl' : 0 < pl := by rw [hpld]; exact div_pos (by exact_mod_cast hpl) (by norm_num)
  have hatU : aVal W * tVal W ≤ aU := by rw [haUd]; linarith
  rw [← hsd] at hs
  rw [← hpld] at hOK
  rw [← hpld, ← hqd] at hq2'
  rw [← hqd] at hq1'
  have htt : tVal W = 1 - W.lam := rfl
  have hta : tVal W = 1 / 2 - aVal W := by unfold tVal aVal; ring
  have ih0 : (I.h0 : ℝ) / 1000000 ≤ W.lam := by
    have := I'.h0; simp only [IC.cell, val_real] at this; exact this
  have ih1 : W.lam ≤ (I.h1 : ℝ) / 1000000 := by
    have := I'.h1; simp only [IC.cell, val_real] at this; exact this
  have ha0 : (I.h0 : ℝ) / 1000000 - 1 / 2 ≤ aVal W := by unfold aVal; linarith
  have hlow := low_deficit W hl (hOK hpl) (show tVal W ≤ Pq by
    rw [htt]; linarith [I'.h0]) (show eps W / 2 + GVal W + FVal / 4 ≤ Pq * pl by
    linarith [I'.e1, I'.G1]) z
  have hedge := edge_extra W _ hs
  set RR : ℝ := (eps W + GVal W) / 2 - W.lam * (eps W / 2 - FVal / 4) - aVal W * GVal W -
    pl * DVal W - Pq * GVal W + 2 * z * GVal W - z ^ 2 * W.lam with hRR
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
  have hbY : b ≤ (S.Yb : ℝ) / 1000000 := by have := R.le; rwa [val_real] at this
  have hcx0 : 0 ≤ ((I.cell.cx : ℚ) : ℝ) := by rw [cx_cast]; linarith [g.e]
  have hxX : ∀ v, ¬ W.deg v < 1 / 2 → degH W v ≤ (S.X : ℝ) / 1000000 := by
    intro v hv
    have h1 := R.miss v hv
    rw [cx_cast] at h1
    have h2 : 0 ≤ tVal W - degH W v := sub_nonneg.mpr (degH_le_t W v)
    have h3 := mul_le_mul_of_nonneg_left hbY h2
    have h4 := (div_le_iff₀ (div_pos hYb' (by norm_num))).mpr (h1.trans h3)
    linarith [I'.h0]
  refine joint_sign W hl1 al be p ((I.h1 : ℝ) / 1000000 - 1 / 2 - s) hp' ?_ E
    (highT W) hE (fun v _ => le_rfl) ?_
  · refine TauGe.mono W hs ?_
    unfold aVal; linarith
  intro v hv
  have hx := hxX v hv
  have hx0 : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
  have hdeg := degH_add_degL W v
  have hY0 : 0 ≤ W.deg v - 1 / 2 := by linarith
  have hYb1 : W.deg v - 1 / 2 ≤ (S.Yb : ℝ) / 1000000 := (R.exc v).trans hbY
  have hMe : missM W v = aVal W + (degH W v - (W.deg v - 1 / 2)) := missM_eq W v
  have hbud := miss_budget W hs (fun u _ => hM u) v hv
  -- coordinates
  set u := 1000000 * degH W v / S.X with hu
  set w := 1000000 * (W.deg v - 1 / 2) / S.Yb with hw
  have ux : (S.X : ℝ) * u = 1000000 * degH W v := mul_div_cancel₀ _ hX'.ne'
  have wY : (S.Yb : ℝ) * w = 1000000 * (W.deg v - 1 / 2) := mul_div_cancel₀ _ hYb'.ne'
  have hVF : VF W I S v u w := ⟨hF, g, I', hv, ux, wY, by rw [← hsd]; exact hs, hr0 v⟩
  have hcut : (S.cutZ I).ev u w ≤ 0 := by
    have h1 := D1_ge W hl I'
    have hD := D_formula W hl
    have a1 := I'.w1; have a2 := I'.e0; have a3 := I'.G0
    simp only [IC.cell, val_real] at a1 a2 a3
    have h2 := mul_le_mul_of_nonneg_right
      (by unfold tVal; linarith : (1 : ℝ) - (I.h1 : ℝ) / 1000000 ≤ tVal W) hM0
    rw [hMe] at hbud
    have e : (S.cutZ I).ev u w = 1000000000000 * (degH W v * (s - degH W v +
        (W.deg v - 1 / 2) - (S.M0 : ℝ) / 1000000) - (aU + 2 * ((I.w1 : ℝ) / 1000000) -
        (I.e0 : ℝ) / 1000000 - (I.G0 : ℝ) / 1000000 -
        (1 - (I.h1 : ℝ) / 1000000) * ((S.M0 : ℝ) / 1000000))) := by
      have hxx : (S.X : ℝ) ^ 2 * u ^ 2 = 1000000000000 * degH W v ^ 2 := by
        rw [← mul_pow, ux]; ring
      have hxY : (S.X : ℝ) * S.Yb * (u * w) = 1000000000000 * (degH W v * (W.deg v - 1 / 2)) := by
        have : (S.X : ℝ) * S.Yb * (u * w) = (S.X * u) * (S.Yb * w) := by ring
        rw [this, ux, wY]; ring
      rw [hsd, haUd]
      unfold SP.cutZ Z2.ev
      push_cast
      linear_combination ((S.s : ℝ) - S.M0) * ux - hxx + hxY
    rw [e]
    linarith
  have hM1' : 0 < degH W v → (S.M1 : ℝ) / 1000000 ≤ missM W v := by
    intro hpos
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hM1
    rcases hM1 with q | q
    · refine le_trans (div_le_div_of_nonneg_right (by exact_mod_cast q) (by norm_num)) (hM v)
    · have h1 := nonisolated_miss W hs hxX v hv hpos
      have q' : (S.M1 : ℝ) ≤ S.s - S.X := by exact_mod_cast q
      refine le_trans ?_ h1
      rw [hsd]
      linarith [div_le_div_of_nonneg_right q' (by norm_num : (0 : ℝ) ≤ 1000000)]
  obtain ⟨posA, posB⟩ := poly_vertex4 hpo hVF
    (div_nonneg (mul_nonneg (by norm_num) hx0) hX'.le)
    ((div_le_one hX').mpr (by linarith)) (div_nonneg (mul_nonneg (by norm_num) hY0) hYb'.le)
    ((div_le_one hYb').mpr (by linarith)) hX' hth (hM v) hM1' hcut
  have ie0 := I'.e0; have ie1 := I'.e1; have iG0 := I'.G0; have iG1 := I'.G1
  have iw0 := I'.w0; have iw1 := I'.w1
  simp only [IC.cell, val_real] at ie0 ie1 iG0 iG1 iw0 iw1
  have t0 : 1 - (I.h1 : ℝ) / 1000000 ≤ tVal W := by rw [htt]; linarith
  have t1 : tVal W ≤ 1 - (I.h0 : ℝ) / 1000000 := by rw [htt]; linarith
  -- the multiplier terms are nonnegative at the graph itself
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) hx0) hX'.le
  have hu1 : u ≤ 1 := (div_le_one hX').mpr (by linarith)
  have hw00 : 0 ≤ w := div_nonneg (mul_nonneg (by norm_num) hY0) hYb'.le
  have hw11 : w ≤ 1 := (div_le_one hYb').mpr (by linarith)
  have hpo' := hpo
  simp only [SP.polyOK4, Bool.and_eq_true, decide_eq_true_eq] at hpo'
  obtain ⟨⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, -⟩, -⟩, -⟩ := hpo'
  have n1 := div_nonneg (Z1.nonneg_ev m1 hu0 hu1 hw00 hw11) (by norm_num : (0 : ℝ) ≤ 1000000)
  have n2 := div_nonneg (Z1.nonneg_ev m2 hu0 hu1 hw00 hw11) (by norm_num : (0 : ℝ) ≤ 1000000)
  have n3 := div_nonneg (Z1.nonneg_ev m3 hu0 hu1 hw00 hw11) (by norm_num : (0 : ℝ) ≤ 1000000)
  have n4 : (0 : ℝ) ≤ (mp.ka : ℝ) / 1000000 := div_nonneg (by exact_mod_cast m4) (by norm_num)
  have hN : 0 ≤ rN ((S.r0 : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) (eps W) (GVal W)
      W.wMass := by
    unfold rN; linarith [floor_affine W hl v _ (havg v)]
  have hDl : 0 ≤ rD ((S.r0 : ℝ) / 1000000) ((S.s : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2)
      (eps W) (tVal W) (GVal W) W.wMass := by
    have h1 := miss_budget W hs (M0 := (2 * W.uMass - (S.r0 : ℝ) / 1000000 * W.lam) /
      (1 - (S.r0 : ℝ) / 1000000)) (fun y _ => miss_floor W y _ hr1 (havg y)) v hv
    have h2 : 0 < 1 - (S.r0 : ℝ) / 1000000 := by linarith
    set r := (S.r0 : ℝ) / 1000000
    set Mz := (2 * W.uMass - r * W.lam) / (1 - r) with hMz
    have h3 : Mz * (1 - r) = 2 * W.uMass - r * W.lam := div_mul_cancel₀ _ h2.ne'
    have h4 := mul_nonneg h2.le (sub_nonneg.mpr h1)
    rw [hMe, D_formula W hl] at h4
    have hu' := u_formula W hl
    have hlam : W.lam = 1 - tVal W := by unfold tVal; ring
    rw [hu', hlam] at h3
    have haa : aVal W = 1 / 2 - tVal W := by linarith
    rw [haa] at h3 h4
    unfold rD
    rw [← hsd]
    have h5 : (degH W v - tVal W) * (Mz * (1 - r)) = (degH W v - tVal W) *
        (2 * (W.wMass + (1 / 2 - tVal W) / 2 - eps W / 2 - GVal W) - r * (1 - tVal W)) := by
      rw [h3]
    linarith
  have posA := posA _ _ _ _ ie0 ie1 t0 t1 iG0 iG1 iw0 iw1
  have a1 := mul_nonneg n1 hN
  have a2 := mul_nonneg n4 hDl
  have a3 := mul_nonneg n2 hN
  have a4 := mul_nonneg n3 hDl
  have posA : 0 < rB I S (degH W v) (W.deg v - 1 / 2) (eps W) (tVal W) (GVal W) W.wMass := by
    linarith
  dsimp only [E]
  rw [hMe]
  have hT0 := highT_nn W v
  set x := degH W v
  set Y := W.deg v - 1 / 2
  let A : ℝ := tVal W * (x * Y - al * x - be * Y) +
    (2 * al * W.wMass + be * (eps W + GVal W)) -
    mu * (tVal W * (x * (aVal W + (x - Y))) - (aVal W + s) * W.wMass) -
    th * (tVal W * ((x - Y) * Y) - RR)
  let cwt : ℝ := (2 * al + mu * ((I.h0 : ℝ) / 1000000 - 1 / 2 + s) - 2 * th * pl) * W.wMass
  have hcw : cwt ≤ (2 * al + mu * ((I.h0 : ℝ) / 1000000 - 1 / 2 + s) - 2 * th * pl) *
      W.wMass := le_rfl
  have erA : ∀ e t G : ℝ, rB I S x Y e t G W.wMass = fA aU pl Pq z al be mu th cwt x Y e t G := by
    intro e t G
    rw [haUd, hpld, hqd, hzd, hal, hbe, hmd, htd]
    unfold rB
    congr 1
    change _ = (2 * al + mu * ((I.h0 : ℝ) / 1000000 - 1 / 2 + s) - 2 * th * pl) * _
    rw [hal, hmd, htd, hpld, hsd]
  have hAge : rB I S x Y (eps W) (tVal W) (GVal W) W.wMass ≤ A := by
    rw [erA]
    have d1 := mul_nonneg (mul_nonneg hmu' hx0) (sub_nonneg.mpr hatU)
    have d2 := mul_nonneg (mul_nonneg hth' hpl'.le) (sub_nonneg.mpr hatU)
    have d3 := mul_nonneg (mul_nonneg hmu' hw0) (sub_nonneg.mpr ha0)
    have hD := D_formula W hl
    have hlam : W.lam = 1 - tVal W := by rw [htt]; ring
    have haa : aVal W = 1 / 2 - tVal W := by rw [hta]; ring
    have hid : A = (2 * al + mu * ((I.h0 : ℝ) / 1000000 - 1 / 2 + s) - 2 * th * pl) * W.wMass +
        be * (eps W + GVal W) + th * ((eps W + GVal W) / 2 -
          (1 - tVal W) * (eps W / 2 - FVal / 4) - ((1 - tVal W) - 1 / 2) * GVal W -
          pl * (aU - eps W - GVal W) - Pq * GVal W + 2 * z * GVal W -
          z ^ 2 * (1 - tVal W)) -
        (al * tVal W + mu * aU) * x - be * tVal W * Y - mu * tVal W * x ^ 2 +
        (1 + mu - th) * tVal W * (x * Y) + th * tVal W * Y ^ 2 +
        mu * x * (aU - aVal W * tVal W) + th * pl * (aU - aVal W * tVal W) +
        mu * W.wMass * (aVal W - ((I.h0 : ℝ) / 1000000 - 1 / 2)) := by
      change tVal W * (x * Y - al * x - be * Y) +
        (2 * al * W.wMass + be * (eps W + GVal W)) -
        mu * (tVal W * (x * (aVal W + (x - Y))) - (aVal W + s) * W.wMass) -
        th * (tVal W * ((x - Y) * Y) - RR) = _
      rw [hRR, hD, hlam]
      rw [haa]
      ring
    rw [hid]
    change cwt + be * (eps W + GVal W) + th * ((eps W + GVal W) / 2 -
          (1 - tVal W) * (eps W / 2 - FVal / 4) - ((1 - tVal W) - 1 / 2) * GVal W -
          pl * (aU - eps W - GVal W) - Pq * GVal W + 2 * z * GVal W -
          z ^ 2 * (1 - tVal W)) -
        (al * tVal W + mu * aU) * x - be * tVal W * Y - mu * tVal W * x ^ 2 +
        (1 + mu - th) * tVal W * (x * Y) + th * tVal W * Y ^ 2 ≤ _
    linarith
  have hApos : 0 < A := lt_of_lt_of_le posA hAge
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
  set cc := 1 + p * Y * (2 * (x - Y) + ((I.h1 : ℝ) / 1000000 - 1 / 2 - s)) with hcc
  rcases le_total cc 0 with q | q
  · have := mul_nonneg (neg_nonneg.mpr q) hT0
    have := div_pos hApos ht
    linarith
  rcases hx0.eq_or_lt with q0 | q0
  · rw [highT_zero v q0.symm, mul_zero, sub_zero]
    exact div_pos hApos ht
  · obtain ⟨f, T1, hT, posB⟩ := posB q0
    have posB := posB _ _ _ _ ie0 ie1 t0 t1 iG0 iG1 iw0 iw1
    rw [← hpd, ← hsd] at posB
    rw [← hsd] at a4
    have posB : 0 < rB I S x Y (eps W) (tVal W) (GVal W) W.wMass -
        tVal W * cc * (eps W / 2 + f * GVal W + T1) := by
      change 0 < _ - tVal W * cc * (eps W / 2 + f * GVal W + T1) at posB
      linarith
    have h1 := mul_le_mul_of_nonneg_left hT (mul_nonneg ht.le q)
    have h2 : 0 < A - tVal W * cc * highT W v := by linarith
    have h3 := div_pos h2 ht
    have e3 : (A - tVal W * cc * highT W v) / tVal W = A / tVal W - cc * highT W v := by
      field_simp
    rw [e3] at h3
    exact h3

/-- Everything the sign leaves need from the scalar part. -/
theorem head_sound (hF : W.FailsStrict (cExt : ℝ)) {C : IC} {kd : ℕ} {i : ℤ} {f : Flo}
    {ps : List ℤ} {S : SP} (I : InC W C.cell) (h : headOK C kd i f ps S = true) :
    ∃ _ : Good C.cell, ∃ b, ∃ _ : Root W C.cell ((val S.Yb : ℚ) : ℝ) b,
      TauGe W (aVal W + (S.s : ℝ) / 1000000) ∧ (0 < S.pl → LowOK W ((S.pl : ℝ) / 1000000)) ∧
      (0 : ℝ) ≤ (S.M0 : ℝ) / 1000000 ∧ (∀ v, (S.M0 : ℝ) / 1000000 ≤ missM W v) ∧
      (∀ v, ∑ u, nbL W v u * nb W.G (nbL W v) u ≤ (S.r0 : ℝ) / 1000000 * degL W v) ∧
      (S.r0 : ℝ) / 1000000 < 1 ∧ S.scalOK C = true := by
  simp only [headOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨g, b, R⟩ := rootOK_sound W hF h1 I
  have hs := sOK2_sound W hF g I h2
  obtain ⟨hM0, hr, hM⟩ := floOK4_sound W hF g I hs h3
  rw [h5, val_real] at hM0
  have hr1 : ((val f.r0 : ℚ) : ℝ) < 1 := by exact_mod_cast hr.2
  rw [h4, val_real] at hr1
  rw [val_real] at hs
  refine ⟨g, b, R, hs, fun hpos => ?_, hM0, fun v => ?_, fun v => ?_, hr1, h7⟩
  · have hv : (0 : ℚ) < val S.pl := by
      unfold val; exact div_pos (by exact_mod_cast hpos) (by norm_num)
    have := ((chain_sound W hF g I R rfl ps 0 (inv_zero W _) (by rw [h6]; exact hv)).ok
      (by rw [h6]; exact_mod_cast hv)).1
    rw [h6, val_real] at this
    exact this
  · have := (hM v).1; rw [val_real, h5] at this; exact this
  · have := (hM v).2; rw [val_real, h4] at this; exact this

theorem check4_sound (hF : W.FailsStrict (cExt : ℝ)) (hl1 : W.lam < 1) :
    ∀ (T : Cert4) (I : IC), check4 T I = true → InC W I.cell → False := by
  intro T
  induction T with
  | se m l r hl hr =>
    intro C h I
    simp only [check4, Bool.and_eq_true] at h
    rcases le_total (eps W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with e1 := q }
    · exact hr _ h.2 { I with e0 := q }
  | sh m l r hl hr =>
    intro C h I
    simp only [check4, Bool.and_eq_true] at h
    rcases le_total W.lam (val m : ℚ) with q | q
    · exact hl _ h.1 { I with h1 := q }
    · exact hr _ h.2 { I with h0 := q }
  | sG m l r hl hr =>
    intro C h I
    simp only [check4, Bool.and_eq_true] at h
    rcases le_total (GVal W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with G1 := q }
    · exact hr _ h.2 { I with G0 := q }
  | sw m l r hl hr =>
    intro C h I
    simp only [check4, Bool.and_eq_true] at h
    rcases le_total W.wMass (val m : ℚ) with q | q
    · exact hl _ h.1 { I with w1 := q }
    · exact hr _ h.2 { I with w0 := q }
  | o3 c => exact fun C h I => check3_sound W hF hl1 c C h I
  | m4 kd s i f =>
    intro C h I
    simp only [check4, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have g := good_sound h1
    have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
    obtain ⟨hM0, -, hM⟩ := floOK4_sound W hF g I (sOK2_sound W hF g I h2) h3
    have h4' := (Rat.cast_lt (K := ℝ)).mpr h4
    push_cast at h4'
    have h5 : tVal W * (val f.M0 : ℚ) ≤ DVal W := by
      rw [← high_missing W, ← hi_sum W, Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hM v).1 (hi_nn W v)
    have h6 := mul_le_mul_of_nonneg_right
      (by unfold tVal; linarith [I.h1] : (1 : ℝ) - C.cell.h1 ≤ tVal W) hM0
    linarith [D1_ge W hl I]
  | sg kd i f ps S opts T0 T =>
    intro C h I
    simp only [check4, Bool.and_eq_true] at h
    obtain ⟨g, b, R, hs, hOK, hM0, hM, havg, hr, hsc⟩ := head_sound W hF I h.1
    refine sign3_sound W hF g I R hs hOK hM0 hM (fun v => ?_) hsc h.2
    have e : ∑ u, nbL W v u * nb W.G (nbL W v) u = 2 * ee W.G (nbL W v) := by unfold ee; ring
    have := havg v
    rw [e] at this
    linarith
  | sm kd i f ps S mp opts T0 T =>
    intro C h I
    simp only [check4, Bool.and_eq_true] at h
    obtain ⟨g, b, R, hs, hOK, hM0, hM, havg, hr, hsc⟩ := head_sound W hF I h.1
    refine sign4_sound W hF g I R hs hOK hM0 hM (fun v => ?_) havg hr hsc h.2
    have e : ∑ u, nbL W v u * nb W.G (nbL W v) u = 2 * ee W.G (nbL W v) := by unfold ee; ring
    have := havg v
    rw [e] at this
    linarith

/-- A checked version-4 certificate closes its rectangle. -/
theorem rect_of_check4 (T : Cert4) (I : IC)
    (hg : 2 * FQ < val I.e0 ∧ 1 / 2 < val I.h0 ∧ val I.h1 < 1)
    (hr : I.G0 = 0 ∧ I.w0 = 0 ∧ (1 - val I.h0) / 2 - val I.e0 ≤ val I.G1 ∧
      (1 - val I.h0) ^ 2 / 3 ≤ val I.w1) (h : check4 T I = true) :
    Rect (1 / 2 + val I.e0) (1 / 2 + val I.e1) (val I.h0) (val I.h1) := by
  intro k W hF a0 a1 b0 b1
  have hl1 : W.lam < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hg.2.2
    push_cast at this
    linarith
  have hc := root_inC W hF I.e0 I.e1 I.h0 I.h1 hg a0 a1 b0 b1
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have r3' := (Rat.cast_le (K := ℝ)).mpr r3
  have r4' := (Rat.cast_le (K := ℝ)).mpr r4
  refine check4_sound W hF hl1 T I h ⟨hc.e0, hc.e1, hc.h0, hc.h1, ?_, hc.G1.trans r3', ?_,
    hc.w1.trans r4'⟩
  · change ((val I.G0 : ℚ) : ℝ) ≤ _
    rw [r1, val_real]; simpa using GVal_nonneg W
  · change ((val I.w0 : ℚ) : ℝ) ≤ _
    rw [r2, val_real, ← hi_edges]; simpa using ee_nonneg W.G (hi_nn W)

theorem chk4_se {m : ℤ} {l r : Cert4} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check4 l ⟨e0, m, h0, h1, G0, G1, w0, w1⟩ = true)
    (hr : check4 r ⟨m, e1, h0, h1, G0, G1, w0, w1⟩ = true) :
    check4 (.se m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk4_sh {m : ℤ} {l r : Cert4} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check4 l ⟨e0, e1, h0, m, G0, G1, w0, w1⟩ = true)
    (hr : check4 r ⟨e0, e1, m, h1, G0, G1, w0, w1⟩ = true) :
    check4 (.sh m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk4_sG {m : ℤ} {l r : Cert4} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check4 l ⟨e0, e1, h0, h1, G0, m, w0, w1⟩ = true)
    (hr : check4 r ⟨e0, e1, h0, h1, m, G1, w0, w1⟩ = true) :
    check4 (.sG m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk4_sw {m : ℤ} {l r : Cert4} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check4 l ⟨e0, e1, h0, h1, G0, G1, w0, m⟩ = true)
    (hr : check4 r ⟨e0, e1, h0, h1, G0, G1, m, w1⟩ = true) :
    check4 (.sw m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

end DHK4.Shoulder
