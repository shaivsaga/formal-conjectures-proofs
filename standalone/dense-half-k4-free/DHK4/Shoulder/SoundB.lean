module

public import DHK4.Shoulder.SoundA

/-! Soundness of the cover floors and of the sign leaf. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

theorem indOK_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {i : ℚ} (g : Good C)
    (I : InC W C) (h : C.indOK i = true) : TauGe W (W.lam - i) := by
  simp only [Cell.indOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, hih⟩, hq1⟩, hq2⟩ := h
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi
  have hih' : (i : ℝ) < C.h0 := by exact_mod_cast hih
  have hFp : 0 < FVal := Scaled.F_pos
  have he0 : (0 : ℝ) < C.e0 := by linarith [g.e]
  have he : 0 < eps W := lt_of_lt_of_le he0 I.e0
  have hG := GVal_nonneg W
  have hl1 : W.lam < 1 := lt_of_le_of_lt I.h1 g.h'
  have hlam : 0 < W.lam := by linarith [g.h, I.h0]
  have hG1 : (0 : ℝ) ≤ C.G1 := hG.trans I.G1
  refine ind_floor W hF he hl1 i hi' (by linarith [I.h0]) fun ρ hρ0 hlo hhi => ?_
  have hE : 0 < eps W * W.lam + GVal W := by linarith [mul_pos he hlam]
  have hd1 : (0 : ℝ) < C.e0 * C.h1 + C.G1 := by
    linarith [mul_pos he0 (lt_of_lt_of_le hlam I.h1)]
  have hd0 : (0 : ℝ) < C.e0 * C.h0 + C.G1 := by
    linarith [mul_pos he0 (by linarith [g.h] : (0 : ℝ) < C.h0)]
  -- the interval for `ρ`
  have hx : (C.e0 : ℝ) * i / (C.e0 * C.h1 + C.G1) ≤ ρ := by
    rw [div_le_iff₀ hd1]
    have a1 : (C.e0 : ℝ) * GVal W ≤ eps W * C.G1 := mul_le_mul I.e0 I.G1 hG he.le
    have a2 : (C.e0 : ℝ) * eps W * W.lam ≤ C.e0 * eps W * C.h1 :=
      mul_le_mul_of_nonneg_left I.h1 (mul_pos he0 he).le
    have a3 : (C.e0 : ℝ) * (eps W * W.lam + GVal W) ≤ eps W * (C.e0 * C.h1 + C.G1) := by
      linarith
    have a4 := mul_le_mul_of_nonneg_left a3 hρ0
    have a5 := mul_le_mul_of_nonneg_left hlo he0.le
    have a6 : eps W * (C.e0 * i) ≤ eps W * (ρ * (C.e0 * C.h1 + C.G1)) := by linarith
    exact le_of_mul_le_mul_left a6 he
  have hy : ρ ≤ ((C.e0 : ℝ) * i + C.G1) / (C.e0 * C.h0 + C.G1) := by
    rw [le_div_iff₀ hd0]
    have b1 : ρ * (eps W * C.h0 + GVal W) ≤ eps W * i + GVal W := by
      have := mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_left I.h0 he.le] :
          eps W * C.h0 + GVal W ≤ eps W * W.lam + GVal W) hρ0
      linarith
    have hih0 : (0 : ℝ) < C.h0 - i := by linarith
    have hρ1 : ρ ≤ 1 := by
      by_contra hc
      have hc' := not_le.mp hc
      have := mul_lt_mul_of_pos_right hc' (by
        linarith [mul_pos he (by linarith [g.h] : (0 : ℝ) < C.h0)] :
          0 < eps W * C.h0 + GVal W)
      linarith [mul_pos he hih0]
    -- `ρ (e h0 - e i ...)`: rewrite as `(1-ρ) G ≥ e (ρ h0 - i)`
    have b2 : eps W * (ρ * C.h0 - i) ≤ (1 - ρ) * GVal W := by linarith
    have b3 : (1 - ρ) * GVal W ≤ (1 - ρ) * C.G1 :=
      mul_le_mul_of_nonneg_left I.G1 (by linarith)
    have b4 : (C.e0 : ℝ) * (ρ * C.h0 - i) ≤ (1 - ρ) * C.G1 := by
      rcases le_total 0 (ρ * C.h0 - i) with q | q
      · linarith [mul_le_mul_of_nonneg_right I.e0 q]
      · have := mul_nonneg he0.le (neg_nonneg.mpr q)
        have := mul_nonneg (sub_nonneg.mpr hρ1) hG1
        linarith
    linarith
  have q1 := quadPos_sound hq1 (z := ρ) (by push_cast; exact hx) (by push_cast; exact hy)
  have q2 := quadPos_sound hq2 (z := ρ) (by push_cast; exact hx) (by push_cast; exact hy)
  push_cast [cQ_cast, FQ_cast] at q1 q2
  have ht0 : (1 : ℝ) - C.h1 ≤ tVal W := by unfold tVal; linarith [I.h1]
  have ht1 : tVal W ≤ (1 : ℝ) - C.h0 := by unfold tVal; linarith [I.h0]
  have ht00 : (0 : ℝ) < 1 - C.h1 := by linarith [g.h']
  have hc8 : (0 : ℝ) < 1 - 8 * (cExt : ℝ) := by norm_num [cExt]
  have hc4 : (0 : ℝ) < 4 * (cExt : ℝ) := by norm_num [cExt]
  have s1 : (1 - (C.h1 : ℝ)) ^ 2 ≤ tVal W ^ 2 := pow_le_pow_left₀ ht00.le ht0 2
  have s2 : ρ ^ 2 * (4 * (cExt : ℝ) * (1 - C.h1) ^ 2 - C.w1) ≤
      ρ ^ 2 * (4 * (cExt : ℝ) * tVal W ^ 2 - W.wMass) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left s1 hc4.le, I.w1])
      (sq_nonneg ρ)
  have s3 : (1 - 8 * (cExt : ℝ)) * i * ρ * tVal W ≤ (1 - 8 * (cExt : ℝ)) * i * ρ * (1 - C.h0) :=
    mul_le_mul_of_nonneg_left ht1 (mul_nonneg (mul_pos hc8 hi').le hρ0)
  have f1 : 0 < 4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 -
      (ρ * tVal W * i + ρ ^ 2 * W.wMass) := by linarith
  refine ⟨by linarith, ?_⟩
  have hd : 0 < eps W / 2 - FVal := by linarith [g.e, I.e0]
  have hde : eps W / 2 - FVal ≤ C.e1 / 2 - FVal := by linarith [I.e1]
  rcases le_total 0 (2 * (i + ρ * tVal W) - 1) with q | q
  · linarith [mul_nonneg hd.le q]
  · have r1 := mul_le_mul_of_nonneg_right hde (neg_nonneg.mpr q)
    have r2 := mul_le_mul_of_nonneg_left ht0 (mul_nonneg (hd.le.trans hde) hρ0)
    linarith

theorem sOK_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s i : ℚ} {kd : ℕ} (g : Good C)
    (I : InC W C) (h : C.sOK s i kd = true) : TauGe W (aVal W + s) := by
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have ha : 0 < aVal W := by unfold aVal; linarith
  have hFp : 0 < FVal := Scaled.F_pos
  have hw0 : 0 ≤ W.wMass := g.w.trans I.w0
  have hu := u_formula W hl
  have ha0 : (C.h0 : ℝ) - 1 / 2 ≤ aVal W := by unfold aVal; linarith [I.h0]
  have ha1 : aVal W ≤ (C.h1 : ℝ) - 1 / 2 := by unfold aVal; linarith [I.h1]
  match kd, h with
  | 0, h =>
    have h' := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h)
    push_cast at h'
    refine TauGe.mono W (tau_two_u W) ?_
    linarith [I.w0, I.e1, I.G1]
  | 1, h =>
    simp only [Cell.sOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h1' := (Rat.cast_le (K := ℝ)).mpr h1
    have h2' := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at h1' h2'
    have hsa : (s : ℝ) * aVal W ≤ C.e0 / 2 - C.w1 := by
      rcases le_total 0 (s : ℝ) with q | q
      · linarith [mul_le_mul_of_nonneg_left ha1 q]
      · linarith [mul_le_mul_of_nonneg_left ha0 (neg_nonneg.mpr q)]
    refine TauGe.mono W (tau_edge W hl) ?_
    rw [le_div_iff₀ ha, hu, D_formula W hl]
    have : tVal W = 1 / 2 - aVal W := by unfold tVal aVal; ring
    rw [this]
    linarith [I.w1, I.e0]
  | 2, h =>
    simp only [Cell.sOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h1' : (0 : ℝ) ≤ s := by exact_mod_cast h1
    have h2' := (Rat.cast_lt (K := ℝ)).mpr h2
    have h3' := (Rat.cast_le (K := ℝ)).mpr h3
    have h4' := (Rat.cast_lt (K := ℝ)).mpr h4
    have h5' := (Rat.cast_le (K := ℝ)).mpr h5
    push_cast [cQ_cast] at h2' h3' h4' h5'
    have hQ : (cExt : ℝ) - C.e1 / 2 - C.G1 ≤ QCoord W := by
      unfold QCoord CVal; linarith [I.e1, I.G1]
    have hQ0 : 0 < QCoord W := lt_of_lt_of_le h2' hQ
    have hWe : WCoord W = 1 / 2 - ((cExt : ℝ) - W.wMass) / aVal W := by
      unfold WCoord; ring
    have hWpos : 0 < WCoord W := by
      rw [hWe]
      have : ((cExt : ℝ) - W.wMass) / aVal W < 1 / 2 := by
        rw [div_lt_iff₀ ha]; linarith [I.w0]
      linarith
    have hWle : WCoord W ≤ 1 / 2 - ((cExt : ℝ) - C.w1) / (C.h1 - 1 / 2) := by
      rw [hWe]
      have : ((cExt : ℝ) - C.w1) / (C.h1 - 1 / 2) ≤ ((cExt : ℝ) - W.wMass) / aVal W :=
        div_le_div₀ (by linarith [I.w1]) (by linarith [I.w1]) ha ha1
      linarith
    refine TauGe.mono W (tau_ratio W hF hl (by linarith [g.e, I.e0]) hQ0 hWpos) ?_
    rw [le_div_iff₀ hWpos, (coord W hl).1]
    linarith [mul_le_mul_of_nonneg_left hWle h1']
  | n + 3, h =>
    simp only [Cell.sOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1' := (Rat.cast_le (K := ℝ)).mpr h.1
    push_cast at h1'
    refine TauGe.mono W (indOK_sound W hF g I h.2) ?_
    unfold aVal
    linarith

/-- A function affine in each of three variables is positive on a box if it is so at corners. -/
theorem corners {f : ℝ → ℝ → ℝ → ℝ} {a0 a1 b0 b1 c0 c1 a b c : ℝ}
    (h1 : ∀ x y l b c, f (x + l * (y - x)) b c = f x b c + l * (f y b c - f x b c))
    (h2 : ∀ x y l a c, f a (x + l * (y - x)) c = f a x c + l * (f a y c - f a x c))
    (h3 : ∀ x y l a b, f a b (x + l * (y - x)) = f a b x + l * (f a b y - f a b x))
    (ha0 : a0 ≤ a) (ha1 : a ≤ a1) (hb0 : b0 ≤ b) (hb1 : b ≤ b1) (hc0 : c0 ≤ c) (hc1 : c ≤ c1)
    (p000 : 0 < f a0 b0 c0) (p001 : 0 < f a0 b0 c1) (p010 : 0 < f a0 b1 c0)
    (p011 : 0 < f a0 b1 c1) (p100 : 0 < f a1 b0 c0) (p101 : 0 < f a1 b0 c1)
    (p110 : 0 < f a1 b1 c0) (p111 : 0 < f a1 b1 c1) : 0 < f a b c := by
  have par : ∀ {x y z : ℝ}, x ≤ z → z ≤ y → ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ z = x + l * (y - x) := by
    intro x y z hx hy
    rcases eq_or_lt_of_le (hx.trans hy) with q | q
    · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul, add_zero]; linarith⟩
    · refine ⟨(z - x) / (y - x), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith), ?_⟩
      rw [div_mul_cancel₀ _ (sub_pos.mpr q).ne']
      ring
  have mix : ∀ {u v l : ℝ}, 0 < u → 0 < v → 0 ≤ l → l ≤ 1 → 0 < u + l * (v - u) := by
    intro u v l hu hv h0 h1
    rcases eq_or_lt_of_le h0 with q | q
    · rw [← q]; linarith
    · have := mul_pos q hv
      have := mul_nonneg (sub_nonneg.mpr h1) hu.le
      linarith
  obtain ⟨l, hl0, hl1, rfl⟩ := par ha0 ha1
  obtain ⟨m, hm0, hm1, rfl⟩ := par hb0 hb1
  obtain ⟨n, hn0, hn1, rfl⟩ := par hc0 hc1
  have q : ∀ a b, 0 < f a b c0 → 0 < f a b c1 → 0 < f a b (c0 + n * (c1 - c0)) :=
    fun a b u v => by rw [h3]; exact mix u v hn0 hn1
  have q' : ∀ a, 0 < f a b0 c0 → 0 < f a b0 c1 → 0 < f a b1 c0 → 0 < f a b1 c1 →
      0 < f a (b0 + m * (b1 - b0)) (c0 + n * (c1 - c0)) :=
    fun a u v u' v' => by rw [h2]; exact mix (q _ _ u v) (q _ _ u' v') hm0 hm1
  rw [h1]
  exact mix (q' _ p000 p001 p010 p011) (q' _ p100 p101 p110 p111) hl0 hl1

end DHK4.Shoulder
