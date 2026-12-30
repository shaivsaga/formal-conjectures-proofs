module

public import DHK4.Shoulder.Sound4

/-! Version 5 = version 4 plus leaves with
* cover kind 5, valid on both sides of `G = c - e/2`. Kind 2 needs `G < c - e/2` on the whole cell and
  kind 4 needs `G ≥ c - e/2`, so a cell that meets the surface has neither, however small it is;
* a second floor for the missed mass, `M ≥ lam - (r0 + 4 G) / (8 C)` (paper section 4). -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

/-- Cover bound `s ≤ 0` valid on both sides of the surface `G = c - e/2`. -/
def Cell.sOK5 (C : Cell) (s : ℚ) : Bool :=
  decide (s ≤ 0) && decide (0 < cQ - C.e1 / 2) && decide (cQ - C.w0 < (C.h0 - 1 / 2) / 2) &&
  decide (s ≤ 1 / 2 - C.G1 / (2 * (cQ - C.e1 / 2)))

def Cell.sOK6 (C : Cell) (s i : ℚ) (kd : ℕ) : Bool := if kd = 5 then C.sOK5 s else C.sOK2 s i kd

/-- `m` is a floor for the missed mass: the old one `M0`, or the one from the low half `J / (2 |J|)`. -/
def Cell.missOK (C : Cell) (r0 M0 m : ℚ) : Bool :=
  decide (m = M0) || (decide (0 ≤ m) && decide (0 < cQ - C.e1 / 2) && decide (m ≤ C.h0 - 1 / 2) &&
    decide (m ≤ C.h0 - (r0 + 4 * C.G1) / (8 * (cQ - C.e1 / 2))))

inductive Cert5
  | se (m : ℤ) (l r : Cert5)
  | sh (m : ℤ) (l r : Cert5)
  | sG (m : ℤ) (l r : Cert5)
  | sw (m : ℤ) (l r : Cert5)
  | o4 (c : Cert4)
  | m5 (kind : ℕ) (s i : ℤ) (f : Flo) (m : ℤ)
  | sg (kind : ℕ) (i : ℤ) (f : Flo) (ps : List ℤ) (S : SP) (opts : List Opt) (T0 T : Tr)
  | sm (kind : ℕ) (i : ℤ) (f : Flo) (ps : List ℤ) (S : SP) (m : MP) (opts : List Opt) (T0 T : Tr)

def headOK5 (I : IC) (kd : ℕ) (i : ℤ) (f : Flo) (ps : List ℤ) (S : SP) : Bool :=
  I.cell.rootOK (val S.Yb) && I.cell.sOK6 (val S.s) (val i) kd && floOK4 I.cell (val S.s) f &&
  decide (f.r0 = S.r0) && I.cell.missOK (val f.r0) (val f.M0) (val S.M0) &&
  decide (I.cell.chain (I.cell.kap (val S.Yb)) 0 ps = val S.pl) && S.scalOK I

def check5 : Cert5 → IC → Bool
  | .se m l r, I => check5 l { I with e1 := m } && check5 r { I with e0 := m }
  | .sh m l r, I => check5 l { I with h1 := m } && check5 r { I with h0 := m }
  | .sG m l r, I => check5 l { I with G1 := m } && check5 r { I with G0 := m }
  | .sw m l r, I => check5 l { I with w1 := m } && check5 r { I with w0 := m }
  | .o4 c, I => check4 c I
  | .m5 kd s i f m, I => I.cell.good && I.cell.sOK6 (val s) (val i) kd && floOK4 I.cell (val s) f &&
      I.cell.missOK (val f.r0) (val f.M0) (val m) && decide (I.cell.D1 < (1 - I.cell.h1) * val m)
  | .sg kd i f ps S opts T0 T, I => headOK5 I kd i f ps S && S.polyOK I opts T0 T
  | .sm kd i f ps S m opts T0 T, I => headOK5 I kd i f ps S && S.polyOK4 I m opts T0 T

variable {k : ℕ} (W : WeightedK4Free k)

theorem sOK5_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s : ℚ} (g : Good C)
    (I : InC W C) (h : C.sOK5 s = true) : TauGe W (aVal W + s) := by
  simp only [Cell.sOK5, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_lt (K := ℝ)).mpr h2
  have h3' := (Rat.cast_lt (K := ℝ)).mpr h3
  have h4' := (Rat.cast_le (K := ℝ)).mpr h4
  push_cast [cQ_cast] at h1' h2' h3' h4'
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have ha : 0 < aVal W := by unfold aVal; linarith
  have ha0 : (C.h0 : ℝ) - 1 / 2 ≤ aVal W := by unfold aVal; linarith [I.h0]
  have hFp : 0 < FVal := Scaled.F_pos
  have he : 0 ≤ eps W := by linarith [g.e, I.e0]
  have hc1 : (cExt : ℝ) - C.e1 / 2 ≤ CVal W := by unfold CVal; linarith [I.e1]
  have hC : 0 < CVal W := lt_of_lt_of_le h2' hc1
  rcases le_or_gt (CVal W) (GVal W) with hCG | hCG
  · refine TauGe.mono W (tau_neg W hF he hC hCG) ?_
    have h5 : GVal W / (2 * CVal W) ≤ C.G1 / (2 * ((cExt : ℝ) - C.e1 / 2)) :=
      div_le_div₀ ((GVal_nonneg W).trans I.G1) I.G1 (by linarith) (by linarith)
    unfold aVal
    linarith
  · have hQ0 : 0 < QCoord W := by unfold QCoord; linarith
    have hWpos : 0 < WCoord W := by
      have hWe : WCoord W = 1 / 2 - ((cExt : ℝ) - W.wMass) / aVal W := by
        unfold WCoord; ring
      have : ((cExt : ℝ) - W.wMass) / aVal W < 1 / 2 := by
        rw [div_lt_iff₀ ha]; linarith [I.w0]
      rw [hWe]; linarith
    refine TauGe.mono W (tau_ratio W hF hl he hQ0 hWpos) ?_
    rw [le_div_iff₀ hWpos, (coord W hl).1]
    linarith [mul_nonneg (neg_nonneg.mpr h1') hWpos.le]

theorem sOK6_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s i : ℚ} {kd : ℕ} (g : Good C)
    (I : InC W C) (h : C.sOK6 s i kd = true) : TauGe W (aVal W + s) := by
  unfold Cell.sOK6 at h
  split_ifs at h with hk
  · exact sOK5_sound W hF g I h
  · exact sOK2_sound W hF g I h

/-- The low half `J / (2 B)`, `J` the low neighbourhood, costs at least `C`. -/
theorem half_nbhd (hF : W.FailsStrict (cExt : ℝ)) (he : 0 ≤ eps W) (y : Fin k) (r : ℝ)
    (hB : 1 / 2 ≤ degL W y)
    (h : ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ r * degL W y) :
    8 * CVal W * degL W y ≤ r + 4 * GVal W := by
  set B := degL W y with hBd
  have hB0 : 0 < B := by linarith
  have hz1 : 1 / (2 * B) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hz0 : 0 < 1 / (2 * B) := by positivity
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / (2 * B) := ⟨_, rfl⟩
  rw [← hz] at hz1 hz0
  have hzB : z * B = 1 / 2 := by rw [hz]; field_simp
  have key := low_half_cost W hF he (fun v => z * nbL W y v)
    (fun v => mul_nonneg hz0.le (nbL_nn W y v))
    (fun v => (mul_le_of_le_one_left (nbL_nn W y v) hz1).trans (nbL_le W y v))
    (by rw [← Finset.mul_sum, nbL_mass]; exact hzB)
  have e1 : ee W.G (fun v => z * nbL W y v) = z ^ 2 * ee W.G (nbL W y) := by
    unfold ee nb
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have e2 : ∑ v, nbL W y v * nb W.G (nbL W y) v = 2 * ee W.G (nbL W y) := by unfold ee; ring
  have e3 : ∑ v, z * nbL W y v * (1 / 2 - W.deg v) ≤ z * GVal W := by
    rw [← lo_gap_sum W, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hz0.le
    by_cases hv : W.deg v < 1 / 2
    · exact mul_le_mul_of_nonneg_right (nbL_le W y v) (by linarith)
    · have q1 : lo W v = 0 := by
        by_contra q; exact hv (lo_low W q)
      have q2 : nbL W y v = 0 := le_antisymm (q1 ▸ nbL_le W y v) (nbL_nn W y v)
      rw [q1, q2]
  rw [e1] at key
  rw [e2] at h
  -- multiply by `4 B² = 1 / z²`
  have h1 : z ^ 2 * ee W.G (nbL W y) ≤ z ^ 2 * (r * B / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg z)
  have h2 : CVal W ≤ z * (r / 4 + GVal W) := by
    have : z ^ 2 * (r * B / 2) = z * (z * B) * r / 2 := by ring
    rw [this, hzB] at h1
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 8 * B)
  have h4 : 8 * B * (z * (r / 4 + GVal W)) = 8 * (z * B) * (r / 4 + GVal W) := by ring
  rw [h4, hzB] at h3
  linarith

theorem missOK_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {r0 M0 m : ℚ} (g : Good C)
    (I : InC W C) (hM0 : (0 : ℝ) ≤ (M0 : ℝ)) (hM : ∀ v, (M0 : ℝ) ≤ missM W v)
    (hr : ∀ v, ∑ u, nbL W v u * nb W.G (nbL W v) u ≤ (r0 : ℝ) * degL W v)
    (h : C.missOK r0 M0 m = true) : (0 : ℝ) ≤ (m : ℝ) ∧ ∀ v, (m : ℝ) ≤ missM W v := by
  simp only [Cell.missOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · rw [h]; exact ⟨hM0, hM⟩
  have h1' : (0 : ℝ) ≤ m := by exact_mod_cast h1
  have h2' := (Rat.cast_lt (K := ℝ)).mpr h2
  have h3' := (Rat.cast_le (K := ℝ)).mpr h3
  have h4' := (Rat.cast_le (K := ℝ)).mpr h4
  push_cast [cQ_cast] at h2' h3' h4'
  refine ⟨h1', fun v => ?_⟩
  have hFp : 0 < FVal := Scaled.F_pos
  have hMd : missM W v = W.lam - degL W v := rfl
  rcases le_total (degL W v) (1 / 2) with q | q
  · rw [hMd]; linarith [I.h0]
  · have h5 := half_nbhd W hF (by linarith [g.e, I.e0]) v r0 q (hr v)
    have hc1 : (cExt : ℝ) - C.e1 / 2 ≤ CVal W := by unfold CVal; linarith [I.e1]
    have h6 := mul_le_mul_of_nonneg_right hc1 (by linarith : (0 : ℝ) ≤ degL W v)
    have h7 : degL W v ≤ ((r0 : ℝ) + 4 * C.G1) / (8 * ((cExt : ℝ) - C.e1 / 2)) := by
      rw [le_div_iff₀ (by linarith)]
      linarith [I.G1]
    rw [hMd]; linarith [I.h0]

/-- Everything the sign leaves need from the scalar part. -/
theorem head_sound5 (hF : W.FailsStrict (cExt : ℝ)) {C : IC} {kd : ℕ} {i : ℤ} {f : Flo}
    {ps : List ℤ} {S : SP} (I : InC W C.cell) (h : headOK5 C kd i f ps S = true) :
    ∃ _ : Good C.cell, ∃ b, ∃ _ : Root W C.cell ((val S.Yb : ℚ) : ℝ) b,
      TauGe W (aVal W + (S.s : ℝ) / 1000000) ∧ (0 < S.pl → LowOK W ((S.pl : ℝ) / 1000000)) ∧
      (0 : ℝ) ≤ (S.M0 : ℝ) / 1000000 ∧ (∀ v, (S.M0 : ℝ) / 1000000 ≤ missM W v) ∧
      (∀ v, ∑ u, nbL W v u * nb W.G (nbL W v) u ≤ (S.r0 : ℝ) / 1000000 * degL W v) ∧
      (S.r0 : ℝ) / 1000000 < 1 ∧ S.scalOK C = true := by
  simp only [headOK5, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨g, b, R⟩ := rootOK_sound W hF h1 I
  have hs := sOK6_sound W hF g I h2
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

theorem check5_sound (hF : W.FailsStrict (cExt : ℝ)) (hl1 : W.lam < 1) :
    ∀ (T : Cert5) (I : IC), check5 T I = true → InC W I.cell → False := by
  intro T
  induction T with
  | se m l r hl hr =>
    intro C h I
    simp only [check5, Bool.and_eq_true] at h
    rcases le_total (eps W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with e1 := q }
    · exact hr _ h.2 { I with e0 := q }
  | sh m l r hl hr =>
    intro C h I
    simp only [check5, Bool.and_eq_true] at h
    rcases le_total W.lam (val m : ℚ) with q | q
    · exact hl _ h.1 { I with h1 := q }
    · exact hr _ h.2 { I with h0 := q }
  | sG m l r hl hr =>
    intro C h I
    simp only [check5, Bool.and_eq_true] at h
    rcases le_total (GVal W) (val m : ℚ) with q | q
    · exact hl _ h.1 { I with G1 := q }
    · exact hr _ h.2 { I with G0 := q }
  | sw m l r hl hr =>
    intro C h I
    simp only [check5, Bool.and_eq_true] at h
    rcases le_total W.wMass (val m : ℚ) with q | q
    · exact hl _ h.1 { I with w1 := q }
    · exact hr _ h.2 { I with w0 := q }
  | o4 c => exact fun C h I => check4_sound W hF hl1 c C h I
  | m5 kd s i f m =>
    intro C h I
    simp only [check5, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩ := h
    have g := good_sound h1
    have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
    obtain ⟨hM0', -, hM'⟩ := floOK4_sound W hF g I (sOK6_sound W hF g I h2) h3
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
    simp only [check5, Bool.and_eq_true] at h
    obtain ⟨g, b, R, hs, hOK, hM0, hM, havg, hr, hsc⟩ := head_sound5 W hF I h.1
    refine sign3_sound W hF g I R hs hOK hM0 hM (fun v => ?_) hsc h.2
    have e : ∑ u, nbL W v u * nb W.G (nbL W v) u = 2 * ee W.G (nbL W v) := by unfold ee; ring
    have := havg v
    rw [e] at this
    linarith
  | sm kd i f ps S mp opts T0 T =>
    intro C h I
    simp only [check5, Bool.and_eq_true] at h
    obtain ⟨g, b, R, hs, hOK, hM0, hM, havg, hr, hsc⟩ := head_sound5 W hF I h.1
    refine sign4_sound W hF g I R hs hOK hM0 hM (fun v => ?_) havg hr hsc h.2
    have e : ∑ u, nbL W v u * nb W.G (nbL W v) u = 2 * ee W.G (nbL W v) := by unfold ee; ring
    have := havg v
    rw [e] at this
    linarith

/-- A checked version-5 certificate closes its rectangle. -/
theorem rect_of_check5 (T : Cert5) (I : IC)
    (hg : 2 * FQ < val I.e0 ∧ 1 / 2 < val I.h0 ∧ val I.h1 < 1)
    (hr : I.G0 = 0 ∧ I.w0 = 0 ∧ (1 - val I.h0) / 2 - val I.e0 ≤ val I.G1 ∧
      (1 - val I.h0) ^ 2 / 3 ≤ val I.w1) (h : check5 T I = true) :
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
  refine check5_sound W hF hl1 T I h ⟨hc.e0, hc.e1, hc.h0, hc.h1, ?_, hc.G1.trans r3', ?_,
    hc.w1.trans r4'⟩
  · change ((val I.G0 : ℚ) : ℝ) ≤ _
    rw [r1, val_real]; simpa using GVal_nonneg W
  · change ((val I.w0 : ℚ) : ℝ) ≤ _
    rw [r2, val_real, ← hi_edges]; simpa using ee_nonneg W.G (hi_nn W)

theorem chk5_se {m : ℤ} {l r : Cert5} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check5 l ⟨e0, m, h0, h1, G0, G1, w0, w1⟩ = true)
    (hr : check5 r ⟨m, e1, h0, h1, G0, G1, w0, w1⟩ = true) :
    check5 (.se m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk5_sh {m : ℤ} {l r : Cert5} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check5 l ⟨e0, e1, h0, m, G0, G1, w0, w1⟩ = true)
    (hr : check5 r ⟨e0, e1, m, h1, G0, G1, w0, w1⟩ = true) :
    check5 (.sh m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk5_sG {m : ℤ} {l r : Cert5} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check5 l ⟨e0, e1, h0, h1, G0, m, w0, w1⟩ = true)
    (hr : check5 r ⟨e0, e1, h0, h1, m, G1, w0, w1⟩ = true) :
    check5 (.sG m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk5_sw {m : ℤ} {l r : Cert5} {e0 e1 h0 h1 G0 G1 w0 w1 : ℤ}
    (hl : check5 l ⟨e0, e1, h0, h1, G0, G1, w0, m⟩ = true)
    (hr : check5 r ⟨e0, e1, h0, h1, G0, G1, m, w1⟩ = true) :
    check5 (.sw m l r) ⟨e0, e1, h0, h1, G0, G1, w0, w1⟩ = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

end DHK4.Shoulder
