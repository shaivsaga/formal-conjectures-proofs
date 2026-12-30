module

public import DHK4.Shoulder.Sound2

/-! Soundness of checker version 2: floors, tree, rectangle. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

theorem sOK2_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s i : ℚ} {kd : ℕ} (g : Good C)
    (I : InC W C) (h : C.sOK2 s i kd = true) : TauGe W (aVal W + s) := by
  unfold Cell.sOK2 at h
  split_ifs at h with hk
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1' := (Rat.cast_lt (K := ℝ)).mpr h1
    have h2' := (Rat.cast_le (K := ℝ)).mpr h2
    have h3' := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast [cQ_cast] at h1' h2' h3'
    have hFp : 0 < FVal := Scaled.F_pos
    have hc1 : (cExt : ℝ) - C.e1 / 2 ≤ CVal W := by unfold CVal; linarith [I.e1]
    have hC : 0 < CVal W := lt_of_lt_of_le h1' hc1
    have hCG : CVal W ≤ GVal W := by unfold CVal; linarith [I.e0, I.G0]
    refine TauGe.mono W (tau_neg W hF (by linarith [g.e, I.e0]) hC hCG) ?_
    have h4 : GVal W / (2 * CVal W) ≤ C.G1 / (2 * ((cExt : ℝ) - C.e1 / 2)) :=
      div_le_div₀ ((GVal_nonneg W).trans I.G1) I.G1 (by linarith) (by linarith)
    unfold aVal
    linarith
  · exact sOK_sound W hF g I h

/-- The low-half expression at the upper corner dominates the one of the graph. -/
theorem mono_bound {C : Cell} (g : Good C) (I : InC W C)
    (hm : C.mono = true) (i : ℝ) (hi0 : 0 ≤ i) (hi : i ≤ aVal W) :
    W.uMass + 2 * (W.lam - i) * GVal W - 4 * CVal W * (W.lam - i) ^ 2 ≤
      C.w1 + (C.h1 - 1 / 2) / 2 - C.e1 / 2 - C.G1 + 2 * (C.h1 - i) * C.G1 -
        4 * ((cExt : ℝ) - C.e1 / 2) * (C.h1 - i) ^ 2 := by
  have hm' := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hm)
  push_cast [cQ_cast] at hm'
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have hG := GVal_nonneg W
  have hu := u_formula W hl
  have hb : 1 / 2 ≤ W.lam - i := by unfold aVal at hi; linarith
  set b := W.lam - i with hbdef
  set b1 := (C.h1 : ℝ) - i with hb1
  have hbb : b ≤ b1 := by rw [hbdef, hb1]; linarith [I.h1]
  -- `eps`: coefficient `2 b₁² - 1/2 ≥ 0`
  have h1 : 0 ≤ (C.e1 - eps W) * (2 * b1 ^ 2 - 1 / 2) :=
    mul_nonneg (sub_nonneg.mpr I.e1) (by nlinarith)
  -- `G`: coefficient `2 b₁ - 1 ≥ 0`
  have h2 : 0 ≤ (C.G1 - GVal W) * (2 * b1 - 1) :=
    mul_nonneg (sub_nonneg.mpr I.G1) (by linarith)
  -- `lam`
  have h3 : 0 ≤ (b1 - b) * (1 / 2 + 2 * GVal W - 4 * CVal W * (b1 + b)) := by
    refine mul_nonneg (by linarith) ?_
    rcases le_total (CVal W) 0 with q | q
    · have := mul_nonneg (neg_nonneg.mpr q) (by linarith : 0 ≤ b1 + b)
      linarith
    · have e1 : CVal W ≤ (cExt : ℝ) - C.e0 / 2 := by unfold CVal; linarith [I.e0]
      have e2 : b1 + b ≤ 2 * C.h1 := by rw [hbdef, hb1]; linarith [I.h1]
      have e3 := mul_le_mul e1 e2 (by linarith) (q.trans e1)
      linarith
  have hlam : aVal W = b + i - 1 / 2 := by unfold aVal; rw [hbdef]; ring
  have hh1 : (C.h1 : ℝ) = b1 + i := by rw [hb1]; ring
  rw [hu, hlam, hh1]
  unfold CVal at h3 ⊢
  linarith [I.w1]

theorem xiBad_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} (I : InC W C)
    (h : C.xiBad = true) : False := by
  simp only [Cell.xiBad, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hg, hm⟩, h1⟩ := h
  have g := good_sound hg
  have hFp : 0 < FVal := Scaled.F_pos
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have h1' := (Rat.cast_lt (K := ℝ)).mpr h1
  push_cast [cQ_cast] at h1'
  have h2 := mono_bound W g I hm 0 le_rfl (by unfold aVal; linarith)
  have h3 := xi_nonneg W hF (by linarith [g.e, I.e0]) hl
  simp only [sub_zero] at h2
  linarith

theorem aff_mix {a b x0 x1 x : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1) (p0 : 0 < a + b * x0)
    (p1 : 0 < a + b * x1) : 0 < a + b * x := by
  rcases le_total 0 b with q | q
  · linarith [mul_le_mul_of_nonneg_left h0 q]
  · linarith [mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr q)]

theorem evBal (C : Cell) (V pi i2 e d : ℚ) (i ρ : ℝ) :
    evQ (C.balCoef V pi i2 e d) (i - i2) ρ =
      ρ * (V + pi * i) - ρ * (1 / 2 + e) * i + ρ ^ 2 * (e * C.h0 + C.G0 - C.w1) +
        4 * (cExt : ℝ) * (i + ρ * (1 - C.h1)) ^ 2 - d * (1 - 2 * (i + ρ * (1 - C.h1))) := by
  unfold evQ Cell.balCoef
  simp only [Matrix.cons_val]
  push_cast [cQ_cast]
  ring

theorem avgOK_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s V pi i1 i2 r0 : ℚ}
    (g : Good C) (I : InC W C) (hs : TauGe W (aVal W + s)) (hr0 : 0 < r0)
    (h : C.avgOK s V pi i1 i2 r0 = true) (y : Fin k) :
    ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ (r0 : ℝ) * degL W y := by
  simp only [Cell.avgOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hV⟩, hi1⟩, hVi⟩, hi2⟩, hpr⟩, hVr⟩, hcov⟩, b1⟩, b2⟩, b3⟩, b4⟩ := h
  have hFp : 0 < FVal := Scaled.F_pos
  have he : 0 < eps W := by linarith [g.e, I.e0]
  have hl1 : W.lam < 1 := lt_of_le_of_lt I.h1 g.h'
  have hV' : (0 : ℝ) ≤ V := by exact_mod_cast hV
  have hi1' : (0 : ℝ) ≤ i1 := by exact_mod_cast hi1
  have hVi' := (Rat.cast_le (K := ℝ)).mpr hVi
  have hi2' := (Rat.cast_le (K := ℝ)).mpr hi2
  have hpr' : (pi : ℝ) ≤ r0 := by exact_mod_cast hpr
  have hVr' := (Rat.cast_le (K := ℝ)).mpr hVr
  push_cast at hVi' hi2' hVr'
  have hr0' : (0 : ℝ) < r0 := by exact_mod_cast hr0
  have hi2a : (i2 : ℝ) ≤ aVal W := by unfold aVal; linarith [I.h0]
  have ht0 : (0 : ℝ) < 1 - C.h1 := by linarith [g.h']
  have htt : (1 : ℝ) - C.h1 ≤ tVal W := by unfold tVal; linarith [I.h1]
  have hc4 : (0 : ℝ) < 4 * (cExt : ℝ) := by norm_num [cExt]
  refine inner_average W y V pi r0 hpr' hr0' hVr' fun u hyu _ => ?_
  refine inner_affine W hs (fun J hJ0 hJ1 hJe hJm => ?_) y u hyu
  refine ind_affine W hF he hl1 V pi i1 i2 (W.lam - (aVal W + s)) hV' hVi' hi1' hi2a ?_ ?_
    J hJ0 hJ1 hJe hJm
  · intro i a b
    have h1 := quadPos_sound hcov (z := i) a b
    push_cast [cQ_cast] at h1
    have h2 := mono_bound W g I hm i (hi1'.trans a) (b.trans hi2a)
    linarith
  · intro i ρ hi0 a b hρ hρ1
    have hx0 : 0 ≤ i - i2 := sub_nonneg.mpr a
    have hx1 : i - i2 ≤ ((1 / 2 - s - i2 : ℚ) : ℝ) := by
      push_cast; unfold aVal at b; linarith
    have hy1 : ρ ≤ ((1 : ℚ) : ℝ) := by rw [Rat.cast_one]; exact hρ1
    have hA : ρ ≤ (i - i2) + ((1 : ℚ) : ℝ) := by rw [Rat.cast_one]; linarith
    have p1 := cubOK_sound b1 hx0 hx1 hρ.le hy1 hA
    have p2 := cubOK_sound b2 hx0 hx1 hρ.le hy1 hA
    have p3 := cubOK_sound b3 hx0 hx1 hρ.le hy1 hA
    have p4 := cubOK_sound b4 hx0 hx1 hρ.le hy1 hA
    rw [evBal] at p1 p2 p3 p4
    push_cast [FQ_cast] at p1 p2 p3 p4
    set κ0 := i + ρ * (1 - (C.h1 : ℝ)) with hκ0
    have q1 := aff_mix (a := ρ * (V + pi * i) - ρ * (1 / 2) * i + ρ ^ 2 * (C.G0 - C.w1) +
      4 * (cExt : ℝ) * κ0 ^ 2) (b := ρ ^ 2 * C.h0 - ρ * i) I.e0 I.e1 (by linarith) (by linarith)
    have q2 := aff_mix (a := ρ * (V + pi * i) - ρ * (1 / 2) * i + ρ ^ 2 * (C.G0 - C.w1) +
      4 * (cExt : ℝ) * κ0 ^ 2 + FVal * (1 - 2 * κ0))
      (b := ρ ^ 2 * C.h0 - ρ * i - (1 - 2 * κ0) / 2) I.e0 I.e1 (by linarith) (by linarith)
    have hκ00 : 0 ≤ κ0 := add_nonneg hi0 (mul_pos hρ ht0).le
    have hκ : κ0 ≤ i + ρ * tVal W := by
      rw [hκ0]; linarith [mul_le_mul_of_nonneg_left htt hρ.le]
    have hκ2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ00 hκ 2) hc4.le
    have hρ2 : ρ ^ 2 * (eps W * C.h0 + C.G0 - C.w1) ≤
        ρ ^ 2 * (eps W * W.lam + GVal W - W.wMass) :=
      mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_left I.h0 he.le, I.G0, I.w1]) (sq_nonneg ρ)
    have hΔ : 0 ≤ eps W / 2 - FVal := by linarith [g.e, I.e0]
    have hκ3 := mul_le_mul_of_nonneg_left hκ hΔ
    exact ⟨by linarith, by linarith⟩

theorem floOK_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s : ℚ} {f : Flo}
    (g : Good C) (I : InC W C) (hs : TauGe W (aVal W + s)) (h : C.floOK s f = true) :
    (0 : ℝ) ≤ (val f.M0 : ℚ) ∧ ∀ y : Fin k, ((val f.M0 : ℚ) : ℝ) ≤ missM W y := by
  simp only [Cell.floOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h3' : (0 : ℝ) ≤ (val f.M0 : ℚ) := by exact_mod_cast h3
  refine ⟨h3', fun y => ?_⟩
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have hr0 : (0 : ℝ) < (val f.r0 : ℚ) := by exact_mod_cast h1
  have hr1 : ((val f.r0 : ℚ) : ℝ) < 1 := by exact_mod_cast h2
  have hB0 : 0 ≤ degL W y := by rw [← lo_nb]; exact nb_nonneg W.G (lo_nn W) y
  rcases h4 with h4 | h4
  · have havg : ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ ((val f.r0 : ℚ) : ℝ) * degL W y := by
      split_ifs at h5 with hm
      · have h5' := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h5)
        push_cast at h5'
        refine (inner_max W hs y).trans (mul_le_mul_of_nonneg_right ?_ hB0)
        unfold aVal; linarith
      · exact avgOK_sound W hF g I hs h1 h5 y
    refine le_trans ?_ (miss_floor W y _ hr1 havg)
    have h4' := (Rat.cast_le (K := ℝ)).mpr h4
    push_cast at h4'
    rw [le_div_iff₀ (by linarith), u_formula W hl]
    have := mul_le_mul_of_nonneg_right I.h0 (by linarith : 0 ≤ 1 - ((val f.r0 : ℚ) : ℝ))
    unfold aVal
    linarith [I.w0, I.e1, I.G1]
  · rw [h4, Rat.cast_zero]
    unfold missM
    linarith [degL_le_lam W y]

/-- Checker version 2 is sound. -/
theorem check2_sound (hF : W.FailsStrict (cExt : ℝ)) (hl1 : W.lam < 1) :
    ∀ (T : Cert2) (C : Cell), check2 T C = true → InC W C → False := by
  intro T
  induction T with
  | se m l r hl hr =>
    intro C h I
    simp only [check2, Bool.and_eq_true] at h
    rcases le_total (eps W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with e1 := q }
    · exact hr _ h.2 { I with e0 := q }
  | sh m l r hl hr =>
    intro C h I
    simp only [check2, Bool.and_eq_true] at h
    rcases le_total W.lam (val m : ℚ) with q | q
    · exact hl _ h.1 { I with h1 := q }
    · exact hr _ h.2 { I with h0 := q }
  | sG m l r hl hr =>
    intro C h I
    simp only [check2, Bool.and_eq_true] at h
    rcases le_total (GVal W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with G1 := q }
    · exact hr _ h.2 { I with G0 := q }
  | sw m l r hl hr =>
    intro C h I
    simp only [check2, Bool.and_eq_true] at h
    rcases le_total W.wMass (val m : ℚ) with q | q
    · exact hl _ h.1 { I with w1 := q }
    · exact hr _ h.2 { I with w0 := q }
  | dC => exact fun C h I => check_sound W hF hl1 .dC C h I
  | dD => exact fun C h I => check_sound W hF hl1 .dD C h I
  | dX => exact fun C h I => xiBad_sound W hF I h
  | dY Yb => exact fun C h I => check_sound W hF hl1 (.dY Yb) C h I
  | dL Yb ps => exact fun C h I => check_sound W hF hl1 (.dL Yb ps) C h I
  | dM kd s i f =>
    intro C h I
    simp only [check2, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have g := good_sound h1
    have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
    obtain ⟨hM0, hM⟩ := floOK_sound W hF g I (sOK2_sound W hF g I h2) h3
    have h4' := (Rat.cast_lt (K := ℝ)).mpr h4
    push_cast at h4'
    have h5 : tVal W * (val f.M0 : ℚ) ≤ DVal W := by
      rw [← high_missing W, ← hi_sum W, Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hM v) (hi_nn W v)
    have h6 := mul_le_mul_of_nonneg_right
      (by unfold tVal; linarith [I.h1] : (1 : ℝ) - C.h1 ≤ tVal W) hM0
    linarith [D1_ge W hl I]
  | sg fuel Yb ps kd s i f r z al be p mu th =>
    intro C h I
    simp only [check2, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨g, b, R⟩ := rootOK_sound W hF h1 I
    have hs := sOK2_sound W hF g I h2
    obtain ⟨hM0, hM⟩ := floOK_sound W hF g I hs h3
    refine signOK2_sound W hF g I R hs (fun hpos => ?_) hM0 (fun v _ => hM v) h4
    exact ((chain_sound W hF g I R rfl ps 0 (inv_zero W _) hpos).ok (by exact_mod_cast hpos)).1

theorem root_inC (hF : W.FailsStrict (cExt : ℝ)) (e0 e1 h0 h1 : ℤ)
    (hg : 2 * FQ < val e0 ∧ 1 / 2 < val h0 ∧ val h1 < 1)
    (a0 : ((1 / 2 + val e0 : ℚ) : ℝ) ≤ W.density) (a1 : W.density ≤ ((1 / 2 + val e1 : ℚ) : ℝ))
    (b0 : ((val h0 : ℚ) : ℝ) ≤ W.lam) (b1 : W.lam ≤ ((val h1 : ℚ) : ℝ)) :
    InC W (rootCell e0 e1 h0 h1) := by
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
  refine ⟨he0, ?_, b0, b1, ?_, ?_, ?_, ?_⟩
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

/-- A checked version-2 certificate closes its rectangle. -/
theorem rect_of_check2 (T : Cert2) (e0 e1 h0 h1 : ℤ)
    (hg : 2 * FQ < val e0 ∧ 1 / 2 < val h0 ∧ val h1 < 1)
    (h : check2 T (rootCell e0 e1 h0 h1) = true) :
    Rect (1 / 2 + val e0) (1 / 2 + val e1) (val h0) (val h1) := by
  intro k W hF a0 a1 b0 b1
  have hl1 : W.lam < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hg.2.2
    push_cast at this
    linarith
  exact check2_sound W hF hl1 T _ h (root_inC W hF e0 e1 h0 h1 hg a0 a1 b0 b1)

theorem chk2_se {m : ℤ} {l r : Cert2} {C : Cell} (hl : check2 l { C with e1 := val m } = true)
    (hr : check2 r { C with e0 := val m } = true) : check2 (.se m l r) C = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk2_sh {m : ℤ} {l r : Cert2} {C : Cell} (hl : check2 l { C with h1 := val m } = true)
    (hr : check2 r { C with h0 := val m } = true) : check2 (.sh m l r) C = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk2_sG {m : ℤ} {l r : Cert2} {C : Cell} (hl : check2 l { C with G1 := val m } = true)
    (hr : check2 r { C with G0 := val m } = true) : check2 (.sG m l r) C = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk2_sw {m : ℤ} {l r : Cert2} {C : Cell} (hl : check2 l { C with w1 := val m } = true)
    (hr : check2 r { C with w0 := val m } = true) : check2 (.sw m l r) C = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

end DHK4.Shoulder
