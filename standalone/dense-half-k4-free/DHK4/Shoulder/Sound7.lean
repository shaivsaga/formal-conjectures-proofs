module

public import DHK4.Shoulder.DegCap

/-! Version 7 = version 6 plus leaves whose missed-mass floor comes from `deg_cap`. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

/-- Constants of the third floor, over `10^6`. -/
structure M3 where
  (al be A i1 D0 : ℤ)

/-- `m` is a floor for the missed mass by `deg_cap`. -/
def Cell.m3OK (C : Cell) (s : ℚ) (q : M3) (m : ℚ) : Bool :=
  let al := val q.al
  let be := val q.be
  let A := val q.A
  let i1 := val q.i1
  let D0 := val q.D0
  let a0 := C.h0 - 1 / 2
  let a1 := C.h1 - 1 / 2
  let t1 := 1 - C.h0
  let c1 := cQ - C.e1 / 2
  let W1 := 1 / 2 - (cQ - C.w1) / a1
  let mu := max a0 (1 / 2 - s)
  let K0 := C.w1 + a1 / 2 - C.e1 / 2 - C.G1 + 2 * C.h1 * C.G1 - 4 * c1 * C.h1 ^ 2
  let K1 := 8 * c1 * C.h1 - 2 * C.G1
  C.good && C.mono && decide (0 ≤ al) && decide (0 ≤ be) && decide (0 ≤ A) && decide (C.w1 ≤ cQ) &&
  decide (0 ≤ i1) && decide (0 ≤ m) && decide (m ≤ a0) && decide (0 < c1) &&
  decide (i1 * (1 + be * (1 / 2 - a0)) ≤ A) && decide (i1 + al * t1 ≤ A) &&
  Cell.quadPos (4 * c1 * be) (be * a0 - 1 - be * K1) (A - be * K0) i1 a1 &&
  Cell.quadPos (4 * c1 * be) (be / 2 - 1 - be * K1) (A - al * t1 - be * K0) i1 a1 &&
  Cell.quadPos be (-(1 + al + be * W1)) (A + al * a0) a0 mu &&
  Cell.quadPos 0 (-(1 + be * W1 - be / 2)) (A - al * t1) a0 mu &&
  decide (D0 ≤ (C.h0 - 1 / 2) * (1 - C.h0) + 2 * C.w0 - C.e1 - C.G1) &&
  decide (D0 ≤ (C.h1 - 1 / 2) * (1 - C.h1) + 2 * C.w0 - C.e1 - C.G1) &&
  ((decide (A * C.h1 - al * D0 < 2 * (C.w0 + a0 / 2 - C.e1 / 2 - C.G1)) &&
    decide (A * (C.h1 - m) - al * (D0 - m * t1) < 2 * (C.w0 + a0 / 2 - C.e1 / 2 - C.G1) - m)) ||
   (decide (4 * C.G1 ≤ 8 * c1 * (C.h0 - m)) &&
    Cell.quadPos (8 * c1) (-(16 * c1 * C.h0) + 4 * C.G1 + A - al * t1)
      (8 * c1 * C.h0 ^ 2 - 4 * C.G1 * C.h0 - A * C.h1 + al * D0) 0 m))

inductive Cert7
  | se (m : ℤ) (l r : Cert7)
  | sh (m : ℤ) (l r : Cert7)
  | sG (m : ℤ) (l r : Cert7)
  | sw (m : ℤ) (l r : Cert7)
  | o6 (c : Cert6)
  | m5 (kind : ℕ) (s i : ℤ) (q : M3) (m : ℤ)
  | sg (kind : ℕ) (i : ℤ) (f : Flo) (q : M3) (ps : List ℤ) (S : SP) (opts : List Opt) (T0 T : Tr)
  | sm (kind : ℕ) (i : ℤ) (f : Flo) (q : M3) (ps : List ℤ) (S : SP) (m : MP) (opts : List Opt) (T0 T : Tr)

def headOK7 (I : IC) (kd : ℕ) (i : ℤ) (f : Flo) (q : M3) (ps : List ℤ) (S : SP) : Bool :=
  I.cell.rootOK (val S.Yb) && I.cell.sOK8 (val S.s) (val i) kd && floOK4 I.cell (val S.s) f &&
  decide (f.r0 = S.r0) && I.cell.m3OK (val S.s) q (val S.M0) &&
  decide (I.cell.chain (I.cell.kap (val S.Yb)) 0 ps = val S.pl) && S.scalOK I

def check7 : Cert7 → IC → Bool
  | .se m l r, I => check7 l { I with e1 := m } && check7 r { I with e0 := m }
  | .sh m l r, I => check7 l { I with h1 := m } && check7 r { I with h0 := m }
  | .sG m l r, I => check7 l { I with G1 := m } && check7 r { I with G0 := m }
  | .sw m l r, I => check7 l { I with w1 := m } && check7 r { I with w0 := m }
  | .o6 c, I => check6 c I
  | .m5 kd s i q m, I => I.cell.good && I.cell.sOK8 (val s) (val i) kd && I.cell.m3OK (val s) q (val m) && decide (I.cell.D1 < (1 - I.cell.h1) * val m)
  | .sg kd i f q ps S opts T0 T, I => headOK7 I kd i f q ps S && S.polyOK I opts T0 T
  | .sm kd i f q ps S m opts T0 T, I => headOK7 I kd i f q ps S && S.polyOK4 I m opts T0 T

variable {k : ℕ} (W : WeightedK4Free k)

theorem lin_between {p q x0 x1 x : ℝ} (h0 : p + q * x0 ≤ 0) (h1 : p + q * x1 ≤ 0)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) : p + q * x ≤ 0 := by
  rcases le_total 0 q with hq | hq
  · linarith [mul_le_mul_of_nonneg_left hx1 hq]
  · linarith [mul_le_mul_of_nonneg_left hx0 (neg_nonneg.mpr hq)]

theorem lin_between' {p q x0 x1 x : ℝ} (h0 : p + q * x0 < 0) (h1 : p + q * x1 < 0)
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) : p + q * x < 0 := by
  rcases le_total 0 q with hq | hq
  · linarith [mul_le_mul_of_nonneg_left hx1 hq]
  · linarith [mul_le_mul_of_nonneg_left hx0 (neg_nonneg.mpr hq)]

theorem m3OK_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s m : ℚ} {q : M3}
    (I : InC W C) (hs : TauGe W (aVal W + s)) (h : C.m3OK s q m = true) :
    (0 : ℝ) ≤ (m : ℝ) ∧ ∀ v, (m : ℝ) ≤ missM W v := by
  simp only [Cell.m3OK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, q1⟩, q2⟩,
    q3⟩, q4⟩, d1⟩, d2⟩, hfin⟩ := h
  have g := good_sound c1
  have c3' : (0 : ℝ) ≤ (val q.al : ℚ) := by exact_mod_cast c3
  have c4' : (0 : ℝ) ≤ (val q.be : ℚ) := by exact_mod_cast c4
  have c5' : (0 : ℝ) ≤ (val q.A : ℚ) := by exact_mod_cast c5
  have c7' : (0 : ℝ) ≤ (val q.i1 : ℚ) := by exact_mod_cast c7
  have c8' : (0 : ℝ) ≤ m := by exact_mod_cast c8
  have c6' := (Rat.cast_le (K := ℝ)).mpr c6
  have c9' := (Rat.cast_le (K := ℝ)).mpr c9
  have c10' := (Rat.cast_lt (K := ℝ)).mpr c10
  have c11' := (Rat.cast_le (K := ℝ)).mpr c11
  have c12' := (Rat.cast_le (K := ℝ)).mpr c12
  have d1' := (Rat.cast_le (K := ℝ)).mpr d1
  have d2' := (Rat.cast_le (K := ℝ)).mpr d2
  push_cast [cQ_cast] at c6' c9' c10' c11' c12' d1' d2'
  have Q1 := fun z => quadPos_sound q1 (z := z)
  have Q2 := fun z => quadPos_sound q2 (z := z)
  have Q3 := fun z => quadPos_sound q3 (z := z)
  have Q4 := fun z => quadPos_sound q4 (z := z)
  push_cast [cQ_cast] at Q1 Q2 Q3 Q4
  obtain ⟨al, hal⟩ : ∃ r : ℝ, r = (val q.al : ℚ) := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ r : ℝ, r = (val q.be : ℚ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ r : ℝ, r = (val q.A : ℚ) := ⟨_, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ r : ℝ, r = (val q.i1 : ℚ) := ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ r : ℝ, r = (val q.D0 : ℚ) := ⟨_, rfl⟩
  simp only [← hal, ← hbe, ← hA, ← hi1, ← hD0] at c3' c4' c5' c7' c11' c12' d1' d2' Q1 Q2 Q3 Q4
  have hFp : 0 < FVal := Scaled.F_pos
  have he : 0 ≤ eps W := by linarith [g.e, I.e0]
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have ha : 0 < aVal W := by unfold aVal; linarith
  have ha0 : (C.h0 : ℝ) - 1 / 2 ≤ aVal W := by unfold aVal; linarith [I.h0]
  have ha1 : aVal W ≤ (C.h1 : ℝ) - 1 / 2 := by unfold aVal; linarith [I.h1]
  have ht0 : 0 ≤ 1 / 2 - aVal W := by unfold aVal; linarith [I.h1, g.h']
  have ht1 : 1 / 2 - aVal W ≤ 1 - (C.h0 : ℝ) := by unfold aVal; linarith [I.h0]
  have halt := mul_le_mul_of_nonneg_left ht1 c3'
  have hala := mul_le_mul_of_nonneg_left ha0 c3'
  have hWle : WCoord W ≤ 1 / 2 - ((cExt : ℝ) - C.w1) / (C.h1 - 1 / 2) := by
    have hWe : WCoord W = 1 / 2 - ((cExt : ℝ) - W.wMass) / aVal W := by unfold WCoord; ring
    rw [hWe]
    have : ((cExt : ℝ) - C.w1) / (C.h1 - 1 / 2) ≤ ((cExt : ℝ) - W.wMass) / aVal W :=
      div_le_div₀ (by linarith [I.w1]) (by linarith [I.w1]) ha ha1
    linarith
  set W1 : ℝ := 1 / 2 - ((cExt : ℝ) - C.w1) / (C.h1 - 1 / 2) with hW1
  have cap := deg_cap W hF hl he hs al be A c3' (by
    intro d ω F hd0 hdt hdω haω hω F3
    obtain ⟨f1, f2, f3⟩ := F3
    have hdmu : d ≤ 1 / 2 - (s : ℝ) := by unfold aVal at hdt; linarith
    have b0 := mul_le_mul_of_nonneg_left ha0 (mul_nonneg c4' hd0)
    have key : ∀ x0 : ℝ, x0 ≤ ω → d + al * (x0 - aVal W) + be * F ≤ A + be * x0 * d →
        d + al * (1 / 2 - aVal W) + be * F ≤ A + be * (1 / 2) * d →
        d + al * (ω - aVal W) + be * F ≤ A + be * ω * d := by
      intro x0 hx e0 e1
      have := lin_between (p := d - al * aVal W + be * F - A) (q := al - be * d)
        (by linarith) (by linarith) hx hω
      linarith
    rcases le_total d i1 with hA1 | hA1
    · have g1 := mul_le_mul_of_nonneg_left f1 c4'
      refine key (aVal W) haω ?_ ?_
      · have h1 : 0 ≤ 1 + be * (1 / 2 - (C.h0 - 1 / 2)) := by
          have := mul_nonneg c4' (by linarith [g.h', I.h0, I.h1] : (0 : ℝ) ≤ 1 / 2 - (C.h0 - 1 / 2))
          linarith
        have h2 := mul_le_mul_of_nonneg_right hA1 h1
        linarith
      · linarith
    rcases le_total d (aVal W) with hda | hda
    · have hb := mono_bound W g I c2 d hd0 hda
      have g2 := mul_le_mul_of_nonneg_left ((f2 hda).trans hb) c4'
      have z1 := Q1 d hA1 (hda.trans ha1)
      have z2 := Q2 d hA1 (hda.trans ha1)
      refine key (aVal W) haω ?_ ?_ <;> linarith
    · have g3 := mul_le_mul_of_nonneg_left
        ((f3 hda).trans (mul_le_mul_of_nonneg_left hWle hd0)) c4'
      have hmx : d ≤ max ((C.h0 : ℝ) - 1 / 2) (1 / 2 - (s : ℝ)) := hdmu.trans (le_max_right _ _)
      have z3 := Q3 d (ha0.trans hda) hmx
      have z4 := Q4 d (ha0.trans hda) hmx
      refine key d hdω ?_ ?_ <;> linarith)
  refine ⟨c8', fun v => ?_⟩
  by_contra hlt
  have hlt := not_le.mp hlt
  have hM0 : 0 ≤ missM W v := by unfold missM; linarith [degL_le_lam W v]
  have hB : degL W v = W.lam - missM W v := by unfold missM; ring
  have hc := cap v
  have hD : D0 ≤ DVal W := by
    rw [D_formula W hl]
    -- `a t` is concave in `lam`
    have h1 : 0 ≤ (W.lam - C.h0) * (C.h1 - W.lam) :=
      mul_nonneg (sub_nonneg.mpr I.h0) (sub_nonneg.mpr I.h1)
    have hat : aVal W * tVal W = (W.lam - 1 / 2) * (1 - W.lam) := rfl
    have h2 : min (((C.h0 : ℝ) - 1 / 2) * (1 - C.h0)) (((C.h1 : ℝ) - 1 / 2) * (1 - C.h1)) ≤
        (W.lam - 1 / 2) * (1 - W.lam) := by
      rcases le_total (C.h0 + W.lam : ℝ) (3 / 2) with r | r
      · refine (min_le_left _ _).trans ?_
        have := mul_nonneg (sub_nonneg.mpr I.h0) (sub_nonneg.mpr r)
        linarith
      · refine (min_le_right _ _).trans ?_
        have := mul_nonneg (sub_nonneg.mpr I.h1)
          (by linarith [I.h0, I.h1] : (0 : ℝ) ≤ C.h1 + W.lam - 3 / 2)
        linarith
    rw [hat]
    have h3 : D0 - 2 * C.w0 + C.e1 + C.G1 ≤
        min (((C.h0 : ℝ) - 1 / 2) * (1 - C.h0)) (((C.h1 : ℝ) - 1 / 2) * (1 - C.h1)) :=
      le_min (by linarith) (by linarith)
    linarith [I.w0, I.e1, I.G1]
  have htt : tVal W ≤ 1 - (C.h0 : ℝ) := by unfold tVal; linarith [I.h0]
  have hup : A * degL W v - al * (DVal W - tVal W * missM W v) ≤
      A * (C.h1 - missM W v) - al * (D0 - missM W v * (1 - C.h0)) := by
    have h1 := mul_le_mul_of_nonneg_left hD c3'
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htt hM0) c3'
    have h3 := mul_le_mul_of_nonneg_left I.h1 c5'
    rw [hB]; linarith
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq] at hfin
  rcases hfin with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have k1' := (Rat.cast_lt (K := ℝ)).mpr k1
    have k2' := (Rat.cast_lt (K := ℝ)).mpr k2
    push_cast at k1' k2'
    rw [← hal, ← hA, ← hD0] at k1' k2'
    have h1 := inner_edges W v
    have hu := u_formula W hl
    have h2 := lin_between' (x := missM W v) (x0 := 0) (x1 := (m : ℝ))
      (p := A * C.h1 - al * D0 - 2 * (C.w0 + (C.h0 - 1 / 2) / 2 - C.e1 / 2 - C.G1))
      (q := -A + al * (1 - C.h0) + 1) (by linarith) (by linarith) hM0 hlt.le
    linarith [I.w0, I.e1, I.G1]
  · have k1' := (Rat.cast_le (K := ℝ)).mpr k1
    have k2' := quadPos_sound k2 (z := missM W v) (by push_cast; exact hM0) hlt.le
    push_cast [cQ_cast] at k1' k2'
    rw [← hal, ← hA, ← hD0] at k2'
    have hB2 : 1 / 2 ≤ degL W v := by rw [hB]; linarith [I.h0]
    have hB0 : 0 < degL W v := by linarith
    obtain ⟨E, hE⟩ : ∃ E, E = ∑ u, nbL W v u * nb W.G (nbL W v) u := ⟨_, rfl⟩
    have h1 := half_nbhd W hF he v (E / degL W v) hB2 (by
      rw [← hE, div_mul_cancel₀ _ hB0.ne'])
    have h2 := mul_le_mul_of_nonneg_right h1 hB0.le
    have e1 : (E / degL W v + 4 * GVal W) * degL W v = E + 4 * GVal W * degL W v := by
      rw [add_mul, div_mul_cancel₀ _ hB0.ne']
    rw [e1] at h2
    rw [← hE] at hc
    -- `B (8 c1 B - 4 G1)` increases in `B`
    obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = (cExt : ℝ) - C.e1 / 2 := ⟨_, rfl⟩
    rw [← hcd] at c10' k1' k2'
    have hcC : c ≤ CVal W := by rw [hcd]; unfold CVal; linarith [I.e1]
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = C.h0 - missM W v := ⟨_, rfl⟩
    have hbB : b ≤ degL W v := by rw [hb, hB]; linarith [I.h0]
    have hb0 : 0 ≤ b := by rw [hb]; linarith [g.h]
    have h3 : 0 ≤ 8 * c * b - 4 * C.G1 := by
      have := mul_le_mul_of_nonneg_left (by rw [hb]; linarith : (C.h0 : ℝ) - m ≤ b) c10'.le
      linarith
    have h4 : b * (8 * c * b - 4 * C.G1) ≤ degL W v * (8 * CVal W * degL W v - 4 * GVal W) := by
      refine mul_le_mul hbB ?_ h3 hB0.le
      have r1 := mul_le_mul hcC hbB hb0 (c10'.le.trans hcC)
      linarith [I.G1]
    have h5 : b * (8 * c * b - 4 * C.G1) = 8 * c * missM W v ^ 2 +
        (-(16 * c * C.h0) + 4 * C.G1) * missM W v + 8 * c * C.h0 ^ 2 - 4 * C.G1 * C.h0 := by
      rw [hb]; ring
    linarith

/-- Everything the sign leaves need from the scalar part. -/
theorem head_sound7 (hF : W.FailsStrict (cExt : ℝ)) {C : IC} {kd : ℕ} {i : ℤ} {f : Flo} {q : M3}
    {ps : List ℤ} {S : SP} (I : InC W C.cell) (h : headOK7 C kd i f q ps S = true) :
    ∃ _ : Good C.cell, ∃ b, ∃ _ : Root W C.cell ((val S.Yb : ℚ) : ℝ) b,
      TauGe W (aVal W + (S.s : ℝ) / 1000000) ∧ (0 < S.pl → LowOK W ((S.pl : ℝ) / 1000000)) ∧
      (0 : ℝ) ≤ (S.M0 : ℝ) / 1000000 ∧ (∀ v, (S.M0 : ℝ) / 1000000 ≤ missM W v) ∧
      (∀ v, ∑ u, nbL W v u * nb W.G (nbL W v) u ≤ (S.r0 : ℝ) / 1000000 * degL W v) ∧
      (S.r0 : ℝ) / 1000000 < 1 ∧ S.scalOK C = true := by
  simp only [headOK7, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨g, b, R⟩ := rootOK_sound W hF h1 I
  have hs := sOK8_sound W hF g I h2
  obtain ⟨-, hr, hM'⟩ := floOK4_sound W hF g I hs h3
  obtain ⟨hM0, hM⟩ := m3OK_sound W hF I hs h5
  rw [val_real] at hM0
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
  · have := hM v; rw [val_real] at this; exact this
  · have := (hM' v).2; rw [val_real, h4] at this; exact this

theorem check7_sound (hF : W.FailsStrict (cExt : ℝ)) (hl1 : W.lam < 1) :
    ∀ (T : Cert7) (I : IC), check7 T I = true → InC W I.cell → False := by
  intro T
  induction T with
  | se m l r hl hr =>
    intro C h I
    simp only [check7, Bool.and_eq_true] at h
    rcases le_total (eps W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with e1 := q }
    · exact hr _ h.2 { I with e0 := q }
  | sh m l r hl hr =>
    intro C h I
    simp only [check7, Bool.and_eq_true] at h
    rcases le_total W.lam (val m : ℚ) with q | q
    · exact hl _ h.1 { I with h1 := q }
    · exact hr _ h.2 { I with h0 := q }
  | sG m l r hl hr =>
    intro C h I
    simp only [check7, Bool.and_eq_true] at h
    rcases le_total (GVal W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with G1 := q }
    · exact hr _ h.2 { I with G0 := q }
  | sw m l r hl hr =>
    intro C h I
    simp only [check7, Bool.and_eq_true] at h
    rcases le_total W.wMass (val m : ℚ) with q | q
    · exact hl _ h.1 { I with w1 := q }
    · exact hr _ h.2 { I with w0 := q }
  | o6 c => exact fun C h I => check6_sound W hF hl1 c C h I
  | m5 kd s i q m =>
    intro C h I
    simp only [check7, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h5⟩, h4⟩ := h
    have g := good_sound h1
    have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
    obtain ⟨hM0, hM⟩ := m3OK_sound W hF I (sOK8_sound W hF g I h2) h5
    have h4' := (Rat.cast_lt (K := ℝ)).mpr h4
    push_cast at h4'
    have h5 : tVal W * (val m : ℚ) ≤ DVal W := by
      rw [← high_missing W, ← hi_sum W, Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hM v) (hi_nn W v)
    have h6 := mul_le_mul_of_nonneg_right
      (by unfold tVal; linarith [I.h1] : (1 : ℝ) - C.cell.h1 ≤ tVal W) hM0
    linarith [D1_ge W hl I]
  | sg kd i f q ps S opts T0 T =>
    intro C h I
    simp only [check7, Bool.and_eq_true] at h
    obtain ⟨g, b, R, hs, hOK, hM0, hM, havg, hr, hsc⟩ := head_sound7 W hF I h.1
    refine sign3_sound W hF g I R hs hOK hM0 hM (fun v => ?_) hsc h.2
    have e : ∑ u, nbL W v u * nb W.G (nbL W v) u = 2 * ee W.G (nbL W v) := by unfold ee; ring
    have := havg v
    rw [e] at this
    linarith
  | sm kd i f q ps S mp opts T0 T =>
    intro C h I
    simp only [check7, Bool.and_eq_true] at h
    obtain ⟨g, b, R, hs, hOK, hM0, hM, havg, hr, hsc⟩ := head_sound7 W hF I h.1
    refine sign4_sound W hF g I R hs hOK hM0 hM (fun v => ?_) havg hr hsc h.2
    have e : ∑ u, nbL W v u * nb W.G (nbL W v) u = 2 * ee W.G (nbL W v) := by unfold ee; ring
    have := havg v
    rw [e] at this
    linarith

/-- A checked version-7 certificate closes its rectangle. -/
theorem rect_of_check7 (T : Cert7) (I : IC)
    (hg : 2 * FQ < val I.e0 ∧ 1 / 2 < val I.h0 ∧ val I.h1 < 1)
    (hr : I.G0 = 0 ∧ I.w0 = 0 ∧ (1 - val I.h0) / 2 - val I.e0 ≤ val I.G1 ∧
      (1 - val I.h0) ^ 2 / 3 ≤ val I.w1) (h : check7 T I = true) :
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
  refine check7_sound W hF hl1 T I h ⟨hc.e0, hc.e1, hc.h0, hc.h1, ?_, hc.G1.trans r3', ?_,
    hc.w1.trans r4'⟩
  · change ((val I.G0 : ℚ) : ℝ) ≤ _
    rw [r1, val_real]; simpa using GVal_nonneg W
  · change ((val I.w0 : ℚ) : ℝ) ≤ _
    rw [r2, val_real, ← hi_edges]; simpa using ee_nonneg W.G (hi_nn W)

theorem chk7_se {m : ℤ} {l r : Cert7} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check7 l ⟨e0, m, h0, h1, G0, G1, w0, w1⟩ = true)
    (hr : check7 r ⟨m, e1, h0, h1, G0, G1, w0, w1⟩ = true) :
    check7 (.se m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk7_sh {m : ℤ} {l r : Cert7} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check7 l ⟨e0, e1, h0, m, G0, G1, w0, w1⟩ = true)
    (hr : check7 r ⟨e0, e1, m, h1, G0, G1, w0, w1⟩ = true) :
    check7 (.sh m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk7_sG {m : ℤ} {l r : Cert7} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check7 l ⟨e0, e1, h0, h1, G0, m, w0, w1⟩ = true)
    (hr : check7 r ⟨e0, e1, h0, h1, m, G1, w0, w1⟩ = true) :
    check7 (.sG m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk7_sw {m : ℤ} {l r : Cert7} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check7 l ⟨e0, e1, h0, h1, G0, G1, w0, m⟩ = true)
    (hr : check7 r ⟨e0, e1, h0, h1, G0, G1, m, w1⟩ = true) :
    check7 (.sw m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

end DHK4.Shoulder
