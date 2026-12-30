module

public import DHK4.Shoulder.Sound5

/-! Version 6 = version 5 plus cover kind 6: no independent low set `I` has a mass `i ≤ a` with
`u + 2 (lam - i) G - 4 C (lam - i)² < a i` (paper section 4, after (11)). On `I` the low degree plus the
gap is at least `a`, so removing `I` from `L` would leave a low half cheaper than `C`. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

/-- Cover bound `s ≤ 1/2 - i` from the excluded independent mass `i ≤ a`. -/
def Cell.sOK7 (C : Cell) (s i : ℚ) : Bool :=
  C.good && C.mono && decide (0 < i) && decide (i ≤ C.h0 - 1 / 2) && decide (s ≤ 1 / 2 - i) &&
  decide (C.w1 + (C.h1 - 1 / 2) / 2 - C.e1 / 2 - C.G1 + 2 * (C.h1 - i) * C.G1 -
    4 * (cQ - C.e1 / 2) * (C.h1 - i) ^ 2 < (C.h0 - 1 / 2) * i)

def Cell.sOK8 (C : Cell) (s i : ℚ) (kd : ℕ) : Bool := if kd = 6 then C.sOK7 s i else C.sOK6 s i kd

inductive Cert6
  | se (m : ℤ) (l r : Cert6)
  | sh (m : ℤ) (l r : Cert6)
  | sG (m : ℤ) (l r : Cert6)
  | sw (m : ℤ) (l r : Cert6)
  | o5 (c : Cert5)
  | m5 (kind : ℕ) (s i : ℤ) (f : Flo) (m : ℤ)
  | sg (kind : ℕ) (i : ℤ) (f : Flo) (ps : List ℤ) (S : SP) (opts : List Opt) (T0 T : Tr)
  | sm (kind : ℕ) (i : ℤ) (f : Flo) (ps : List ℤ) (S : SP) (m : MP) (opts : List Opt) (T0 T : Tr)

def headOK6 (I : IC) (kd : ℕ) (i : ℤ) (f : Flo) (ps : List ℤ) (S : SP) : Bool :=
  I.cell.rootOK (val S.Yb) && I.cell.sOK8 (val S.s) (val i) kd && floOK4 I.cell (val S.s) f &&
  decide (f.r0 = S.r0) && I.cell.missOK (val f.r0) (val f.M0) (val S.M0) &&
  decide (I.cell.chain (I.cell.kap (val S.Yb)) 0 ps = val S.pl) && S.scalOK I

def check6 : Cert6 → IC → Bool
  | .se m l r, I => check6 l { I with e1 := m } && check6 r { I with e0 := m }
  | .sh m l r, I => check6 l { I with h1 := m } && check6 r { I with h0 := m }
  | .sG m l r, I => check6 l { I with G1 := m } && check6 r { I with G0 := m }
  | .sw m l r, I => check6 l { I with w1 := m } && check6 r { I with w0 := m }
  | .o5 c, I => check5 c I
  | .m5 kd s i f m, I => I.cell.good && I.cell.sOK8 (val s) (val i) kd && floOK4 I.cell (val s) f &&
      I.cell.missOK (val f.r0) (val f.M0) (val m) && decide (I.cell.D1 < (1 - I.cell.h1) * val m)
  | .sg kd i f ps S opts T0 T, I => headOK6 I kd i f ps S && S.polyOK I opts T0 T
  | .sm kd i f ps S m opts T0 T, I => headOK6 I kd i f ps S && S.polyOK4 I m opts T0 T

variable {k : ℕ} (W : WeightedK4Free k)

theorem remainder_gap (hF : W.FailsStrict (cExt : ℝ)) (he : 0 ≤ eps W) (I : Fin k → ℝ)
    (h0 : ∀ v, 0 ≤ I v) (h1 : ∀ v, I v ≤ lo W v) (hI : ee W.G I = 0)
    (hi : ∑ v, I v ≤ aVal W) :
    4 * CVal W * (W.lam - ∑ v, I v) ^ 2 + aVal W * ∑ v, I v ≤
      W.uMass + 2 * (W.lam - ∑ v, I v) * GVal W := by
  have hz : ∀ v, ¬ W.deg v < 1 / 2 → I v = 0 := fun v hv => by
    have h2 := h1 v
    unfold lo at h2
    rw [ite_eq_right hv] at h2
    exact le_antisymm h2 (h0 v)
  have hpt : ∑ v, I v * aVal W ≤ ∑ v, I v * degL W v + ∑ v, I v * (1 / 2 - W.deg v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (h0 v)
    have := missDelta_nn W v
    unfold missDelta tVal at this
    unfold aVal
    linarith [degH_add_degL W v]
  have hG0 : 0 ≤ ∑ v, I v * (1 / 2 - W.deg v) := by
    refine Finset.sum_nonneg fun v _ => ?_
    by_cases hv : W.deg v < 1 / 2
    · exact mul_nonneg (h0 v) (by linarith)
    · rw [hz v hv, zero_mul]
  rw [← Finset.sum_mul] at hpt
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

theorem sOK7_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s i : ℚ}
    (I : InC W C) (h : C.sOK7 s i = true) : TauGe W (aVal W + s) := by
  simp only [Cell.sOK7, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have g := good_sound h1
  have h3' : (0 : ℝ) < i := by exact_mod_cast h3
  have h4' := (Rat.cast_le (K := ℝ)).mpr h4
  have h5' := (Rat.cast_le (K := ℝ)).mpr h5
  have h6' := (Rat.cast_lt (K := ℝ)).mpr h6
  push_cast [cQ_cast] at h4' h5' h6'
  have hFp : 0 < FVal := Scaled.F_pos
  have ha0 : (C.h0 : ℝ) - 1 / 2 ≤ aVal W := by unfold aVal; linarith [I.h0]
  intro S hS
  by_contra hlt
  have hm := onS_mass W hS
  set q := W.lam - coverWeight W S with hq
  have hiq : (i : ℝ) < q := by
    have : aVal W + s ≤ W.lam - i := by unfold aVal; linarith
    linarith [not_le.mp hlt]
  have hq0 : 0 < q := h3'.trans hiq
  have hz0 : 0 ≤ (i : ℝ) / q := by positivity
  have hz1 : (i : ℝ) / q ≤ 1 := (div_le_one hq0).mpr hiq.le
  have hR : ∀ v, 0 ≤ lo W v - onS W S v := fun v => sub_nonneg.mpr (onS_le W S v)
  have hmass : ∑ v, (i : ℝ) / q * (lo W v - onS W S v) = i := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, lo_sum, hm, ← hq]
    exact div_mul_cancel₀ _ hq0.ne'
  have key := remainder_gap W hF (by linarith [g.e, I.e0])
    (fun v => (i : ℝ) / q * (lo W v - onS W S v)) (fun v => mul_nonneg hz0 (hR v))
    (fun v => (mul_le_of_le_one_left (hR v) hz1).trans (by linarith [onS_nn W S v]))
    (rest_ee W hS _) (by rw [hmass]; exact h4'.trans ha0)
  rw [hmass] at key
  have hb := mono_bound W g I h2 i h3'.le (h4'.trans ha0)
  have h7 := mul_le_mul_of_nonneg_right ha0 h3'.le
  linarith

theorem sOK8_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s i : ℚ} {kd : ℕ} (g : Good C)
    (I : InC W C) (h : C.sOK8 s i kd = true) : TauGe W (aVal W + s) := by
  unfold Cell.sOK8 at h
  split_ifs at h with hk
  · exact sOK7_sound W hF I h
  · exact sOK6_sound W hF g I h

/-- Everything the sign leaves need from the scalar part. -/
theorem head_sound6 (hF : W.FailsStrict (cExt : ℝ)) {C : IC} {kd : ℕ} {i : ℤ} {f : Flo}
    {ps : List ℤ} {S : SP} (I : InC W C.cell) (h : headOK6 C kd i f ps S = true) :
    ∃ _ : Good C.cell, ∃ b, ∃ _ : Root W C.cell ((val S.Yb : ℚ) : ℝ) b,
      TauGe W (aVal W + (S.s : ℝ) / 1000000) ∧ (0 < S.pl → LowOK W ((S.pl : ℝ) / 1000000)) ∧
      (0 : ℝ) ≤ (S.M0 : ℝ) / 1000000 ∧ (∀ v, (S.M0 : ℝ) / 1000000 ≤ missM W v) ∧
      (∀ v, ∑ u, nbL W v u * nb W.G (nbL W v) u ≤ (S.r0 : ℝ) / 1000000 * degL W v) ∧
      (S.r0 : ℝ) / 1000000 < 1 ∧ S.scalOK C = true := by
  simp only [headOK6, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨g, b, R⟩ := rootOK_sound W hF h1 I
  have hs := sOK8_sound W hF g I h2
  obtain ⟨hM0', hr, hM'⟩ := floOK4_sound W hF g I hs h3
  obtain ⟨hM0, hM⟩ := missOK_sound W hF g I hM0' (fun v => (hM' v).1) (fun v => (hM' v).2) h5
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

theorem check6_sound (hF : W.FailsStrict (cExt : ℝ)) (hl1 : W.lam < 1) :
    ∀ (T : Cert6) (I : IC), check6 T I = true → InC W I.cell → False := by
  intro T
  induction T with
  | se m l r hl hr =>
    intro C h I
    simp only [check6, Bool.and_eq_true] at h
    rcases le_total (eps W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with e1 := q }
    · exact hr _ h.2 { I with e0 := q }
  | sh m l r hl hr =>
    intro C h I
    simp only [check6, Bool.and_eq_true] at h
    rcases le_total W.lam (val m : ℚ) with q | q
    · exact hl _ h.1 { I with h1 := q }
    · exact hr _ h.2 { I with h0 := q }
  | sG m l r hl hr =>
    intro C h I
    simp only [check6, Bool.and_eq_true] at h
    rcases le_total (GVal W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with G1 := q }
    · exact hr _ h.2 { I with G0 := q }
  | sw m l r hl hr =>
    intro C h I
    simp only [check6, Bool.and_eq_true] at h
    rcases le_total W.wMass (val m : ℚ) with q | q
    · exact hl _ h.1 { I with w1 := q }
    · exact hr _ h.2 { I with w0 := q }
  | o5 c => exact fun C h I => check5_sound W hF hl1 c C h I
  | m5 kd s i f m =>
    intro C h I
    simp only [check6, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩ := h
    have g := good_sound h1
    have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
    obtain ⟨hM0', -, hM'⟩ := floOK4_sound W hF g I (sOK8_sound W hF g I h2) h3
    obtain ⟨hM0, hM⟩ := missOK_sound W hF g I hM0' (fun v => (hM' v).1) (fun v => (hM' v).2) h5
    have h4' := (Rat.cast_lt (K := ℝ)).mpr h4
    push_cast at h4'
    have h5 : tVal W * (val m : ℚ) ≤ DVal W := by
      rw [← high_missing W, ← hi_sum W, Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hM v) (hi_nn W v)
    have h6 := mul_le_mul_of_nonneg_right
      (by unfold tVal; linarith [I.h1] : (1 : ℝ) - C.cell.h1 ≤ tVal W) hM0
    linarith [D1_ge W hl I]
  | sg kd i f ps S opts T0 T =>
    intro C h I
    simp only [check6, Bool.and_eq_true] at h
    obtain ⟨g, b, R, hs, hOK, hM0, hM, havg, hr, hsc⟩ := head_sound6 W hF I h.1
    refine sign3_sound W hF g I R hs hOK hM0 hM (fun v => ?_) hsc h.2
    have e : ∑ u, nbL W v u * nb W.G (nbL W v) u = 2 * ee W.G (nbL W v) := by unfold ee; ring
    have := havg v
    rw [e] at this
    linarith
  | sm kd i f ps S mp opts T0 T =>
    intro C h I
    simp only [check6, Bool.and_eq_true] at h
    obtain ⟨g, b, R, hs, hOK, hM0, hM, havg, hr, hsc⟩ := head_sound6 W hF I h.1
    refine sign4_sound W hF g I R hs hOK hM0 hM (fun v => ?_) havg hr hsc h.2
    have e : ∑ u, nbL W v u * nb W.G (nbL W v) u = 2 * ee W.G (nbL W v) := by unfold ee; ring
    have := havg v
    rw [e] at this
    linarith

/-- A checked version-6 certificate closes its rectangle. -/
theorem rect_of_check6 (T : Cert6) (I : IC)
    (hg : 2 * FQ < val I.e0 ∧ 1 / 2 < val I.h0 ∧ val I.h1 < 1)
    (hr : I.G0 = 0 ∧ I.w0 = 0 ∧ (1 - val I.h0) / 2 - val I.e0 ≤ val I.G1 ∧
      (1 - val I.h0) ^ 2 / 3 ≤ val I.w1) (h : check6 T I = true) :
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
  refine check6_sound W hF hl1 T I h ⟨hc.e0, hc.e1, hc.h0, hc.h1, ?_, hc.G1.trans r3', ?_,
    hc.w1.trans r4'⟩
  · change ((val I.G0 : ℚ) : ℝ) ≤ _
    rw [r1, val_real]; simpa using GVal_nonneg W
  · change ((val I.w0 : ℚ) : ℝ) ≤ _
    rw [r2, val_real, ← hi_edges]; simpa using ee_nonneg W.G (hi_nn W)

theorem chk6_se {m : ℤ} {l r : Cert6} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check6 l ⟨e0, m, h0, h1, G0, G1, w0, w1⟩ = true)
    (hr : check6 r ⟨m, e1, h0, h1, G0, G1, w0, w1⟩ = true) :
    check6 (.se m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk6_sh {m : ℤ} {l r : Cert6} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check6 l ⟨e0, e1, h0, m, G0, G1, w0, w1⟩ = true)
    (hr : check6 r ⟨e0, e1, m, h1, G0, G1, w0, w1⟩ = true) :
    check6 (.sh m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk6_sG {m : ℤ} {l r : Cert6} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check6 l ⟨e0, e1, h0, h1, G0, m, w0, w1⟩ = true)
    (hr : check6 r ⟨e0, e1, h0, h1, m, G1, w0, w1⟩ = true) :
    check6 (.sG m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk6_sw {m : ℤ} {l r : Cert6} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check6 l ⟨e0, e1, h0, h1, G0, G1, w0, m⟩ = true)
    (hr : check6 r ⟨e0, e1, h0, h1, G0, G1, m, w1⟩ = true) :
    check6 (.sw m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

end DHK4.Shoulder
