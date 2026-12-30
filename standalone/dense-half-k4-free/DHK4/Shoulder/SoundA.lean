module

public import DHK4.Shoulder.Checker
public import DHK4.Shoulder.LowDeficit
public import DHK4.Shoulder.IndFloor

/-! Soundness of the scalar parts of the checker. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

theorem cQ_cast : ((cQ : ℚ) : ℝ) = (cExt : ℝ) := by
  unfold cQ cExt; rfl

theorem FQ_cast : ((FQ : ℚ) : ℝ) = FVal := by
  unfold FQ FVal
  push_cast
  rw [cQ_cast]

theorem TauGe.mono {a b : ℝ} (h : TauGe W b) (hab : a ≤ b) : TauGe W a :=
  fun S hS => hab.trans (h S hS)

structure InC (C : Cell) : Prop where
  e0 : (C.e0 : ℝ) ≤ eps W
  e1 : eps W ≤ C.e1
  h0 : (C.h0 : ℝ) ≤ W.lam
  h1 : W.lam ≤ C.h1
  G0 : (C.G0 : ℝ) ≤ GVal W
  G1 : GVal W ≤ C.G1
  w0 : (C.w0 : ℝ) ≤ W.wMass
  w1 : W.wMass ≤ C.w1

structure Good (C : Cell) : Prop where
  e : 2 * FVal < C.e0
  h : (1 / 2 : ℝ) < C.h0
  h' : (C.h1 : ℝ) < 1
  G : (0 : ℝ) ≤ C.G0
  w : (0 : ℝ) ≤ C.w0

theorem good_sound {C : Cell} (h : C.good = true) : Good C := by
  simp only [Cell.good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  have a' := (Rat.cast_lt (K := ℝ)).mpr a
  have b' := (Rat.cast_lt (K := ℝ)).mpr b
  have c' := (Rat.cast_lt (K := ℝ)).mpr c
  have d' := (Rat.cast_le (K := ℝ)).mpr d
  have e' := (Rat.cast_le (K := ℝ)).mpr e
  push_cast [FQ_cast] at a' b' c' d' e'
  exact ⟨a', b', c', d', e'⟩

theorem atU_le {C : Cell} (I : InC W C) : aVal W * tVal W ≤ (C.atU : ℝ) := by
  have h0 := I.h0
  have h1 := I.h1
  unfold aVal tVal Cell.atU
  split_ifs with a b
  · have a' := (Rat.cast_le (K := ℝ)).mpr a
    push_cast at a' ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0 ≤ 3 / 2 - W.lam - (C.h1 : ℝ))]
  · have b' := (Rat.cast_le (K := ℝ)).mpr b
    push_cast at b' ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) (by linarith : 0 ≤ W.lam + (C.h0 : ℝ) - 3 / 2)]
  · push_cast
    nlinarith [sq_nonneg (W.lam - 3 / 4)]

theorem D1_ge {C : Cell} (hl : 1 / 2 < W.lam) (I : InC W C) : DVal W ≤ (C.D1 : ℝ) := by
  have h := atU_le W I
  rw [D_formula W hl]
  unfold Cell.D1
  push_cast
  linarith [I.e0, I.G0, I.w1]

theorem cx_cast (C : Cell) : ((C.cx : ℚ) : ℝ) = C.e0 / 2 + FVal / 4 := by
  unfold Cell.cx
  push_cast [FQ_cast]
  ring

/-- What `rootOK` gives: the largest excess `b` is at most `Yb`. -/
structure Root (C : Cell) (Yb b : ℝ) : Prop where
  pos : 0 < b
  le : b ≤ Yb
  Z : eps W + GVal W ≤ tVal W * b
  exc : ∀ u, W.deg u - 1 / 2 ≤ b
  miss : ∀ v, ¬ W.deg v < 1 / 2 → (C.cx : ℝ) ≤ (tVal W - degH W v) * b

theorem rootOK_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {Yb : ℚ}
    (h : C.rootOK Yb = true) (I : InC W C) : Good C ∧ ∃ b, Root W C (Yb : ℝ) b := by
  simp only [Cell.rootOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg, h0⟩, h1⟩, h2⟩ := h
  have g := good_sound hg
  refine ⟨g, ?_⟩
  have h0' := (Rat.cast_lt (K := ℝ)).mpr h0
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast [cx_cast] at h0' h1' h2'
  have hFp : 0 < FVal := Scaled.F_pos
  have hG := GVal_nonneg W
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have hl1 : W.lam < 1 := lt_of_le_of_lt I.h1 g.h'
  obtain ⟨b, hb, hr, hZ, hall⟩ := root_bounds W hF hl hl1 (lt_of_lt_of_le g.e I.e0)
  have hquot : (C.G0 : ℝ) / C.h1 ≤ GVal W / W.lam :=
    div_le_div₀ hG I.G0 (by linarith) I.h1
  set L : ℝ := 1 / 2 - (C.G0 : ℝ) / C.h1 with hL
  have hbq : b * b - L * b + (C.e0 / 2 + FVal / 4) ≤ 0 := by
    have e1 : (eps W / 2 + FVal / 4) / b ≤ L - b := by linarith
    have e2 := (div_le_iff₀ hb).mp e1
    linarith [I.e0]
  have hbY : b ≤ Yb := by
    by_contra hc
    have hc' : (Yb : ℝ) < b := not_le.mp hc
    have := mul_pos (sub_pos.mpr hc') (by linarith : 0 < b + Yb - L)
    linarith
  refine ⟨b, hb, hbY, hZ, fun u => ?_, fun v hv => ?_⟩
  · by_cases hu : W.deg u < 1 / 2
    · linarith
    · exact (hall u hu).1
  · have h3 := (hall v hv).2
    have h4 : 0 ≤ (W.deg v - 1 / 2) / degL W v * GVal W :=
      mul_nonneg (div_nonneg (by linarith) (by rw [← lo_nb]; exact nb_nonneg W.G (lo_nn W) v)) hG
    rw [cx_cast]
    linarith [I.e0]

/-- Invariant of the bootstrap. -/
structure Inv (κ p : ℝ) : Prop where
  nn : 0 ≤ p
  gap : ∀ v, p * (W.deg v - tVal W - κ * DVal W) ≤ nb W.G (gapP W) v
  ok : 0 < p → LowOK W p ∧
    ∀ v, W.deg v < 1 / 2 → p ≤ (1 / 2 - W.deg v) + p * κ * missDelta W v

theorem chain_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {Yb κ : ℚ} {b : ℝ} (g : Good C)
    (I : InC W C) (R : Root W C (Yb : ℝ) b) (hκ : κ = C.kap Yb) (ps : List ℤ) :
    ∀ pp : ℚ, Inv W κ pp → 0 < C.chain κ pp ps → Inv W κ (C.chain κ pp ps : ℚ) := by
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have hFp : 0 < FVal := Scaled.F_pos
  have hcx : (0 : ℝ) < C.e0 / 2 + FVal / 4 := by linarith [g.e]
  have hκr : (κ : ℝ) = Yb / (C.e0 / 2 + FVal / 4) := by
    rw [hκ]; unfold Cell.kap; rw [Rat.cast_div, cx_cast]
  have hYb : (0 : ℝ) < Yb := lt_of_lt_of_le R.pos R.le
  have hκ0 : (0 : ℝ) ≤ κ := by rw [hκr]; exact div_nonneg hYb.le hcx.le
  have hκb : b ≤ κ * (eps W / 2 + FVal / 4) := by
    have : (κ : ℝ) * (C.e0 / 2 + FVal / 4) = Yb := by rw [hκr]; exact div_mul_cancel₀ _ hcx.ne'
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith [I.e0] : (C.e0 : ℝ) / 2 + FVal / 4 ≤ eps W / 2 + FVal / 4) hκ0
    linarith [R.le]
  induction ps with
  | nil => intro pp hI _; exact hI
  | cons n ps ih =>
    intro pp hI hpos
    unfold Cell.chain at hpos ⊢
    dsimp only at hpos ⊢
    split_ifs at hpos ⊢ with hc
    · refine ih _ ?_ hpos
      obtain ⟨hp, hq⟩ := hc
      have hp' : (0 : ℝ) < (val n : ℚ) := by exact_mod_cast hp
      have hq' := (Rat.cast_lt (K := ℝ)).mpr hq
      push_cast [cQ_cast] at hq'
      set p : ℝ := ((val n : ℚ) : ℝ) with hpdef
      have hD := D1_ge W hl I
      set l : ℝ := pp * (1 / 2 - p - (1 - C.h0) - κ * C.D1) with hldef
      have hOK : LowOK W p := by
        refine lowOK_step W hF (lt_of_lt_of_le g.e I.e0) p l hp' ?_ ?_
        · intro v hv hgp
          refine le_trans ?_ (hI.gap v)
          refine mul_le_mul_of_nonneg_left ?_ hI.nn
          have := mul_le_mul_of_nonneg_left hD hκ0
          unfold tVal
          linarith [I.h0]
        · refine lt_of_le_of_lt ?_ hq'
          have m1 := mul_le_mul_of_nonneg_left
            (by linarith [I.e1, I.G1] : (1 / 2 - p) / 2 + (eps W + GVal W - l) ≤
              (1 / 2 - p) / 2 + ((C.e1 : ℝ) + C.G1 - l)) (by linarith : 0 ≤ 2 * p)
          have m2 := mul_le_mul_of_nonneg_left
            (by linarith [I.e1] : 1 / 2 + eps W ≤ 1 / 2 + (C.e1 : ℝ))
            (by positivity : 0 ≤ 2 * p ^ 2)
          linarith
      have hpt := low_pointwise W hp' hOK hκ0 R.exc hκb (by linarith [I.e0])
      exact ⟨hp'.le, gap_nbhd W hl hp' hκ0 hpt, fun _ => ⟨hOK, hpt⟩⟩
    · exact absurd hpos (lt_irrefl _)

theorem inv_zero (κ : ℝ) : Inv W κ ((0 : ℚ) : ℝ) := by
  refine ⟨by simp, fun v => ?_, fun h => ?_⟩
  · rw [Rat.cast_zero, zero_mul]; exact nb_nonneg W.G (gapP_nn W) v
  · simp at h

theorem concave_pos {A B E x y z : ℝ} (hA : A ≤ 0) (h1 : 0 < A * x ^ 2 + B * x + E)
    (h2 : 0 < A * y ^ 2 + B * y + E) (hx : x ≤ z) (hy : z ≤ y) : 0 < A * z ^ 2 + B * z + E := by
  rcases eq_or_lt_of_le hx with q | q
  · rw [← q]; exact h1
  have e : (y - x) * (A * z ^ 2 + B * z + E) =
      (y - z) * (A * x ^ 2 + B * x + E) + (z - x) * (A * y ^ 2 + B * y + E) +
      (-A) * ((z - x) * (y - z) * (y - x)) := by ring
  have p1 := mul_nonneg (sub_nonneg.mpr hy) h1.le
  have p2 := mul_pos (sub_pos.mpr q) h2
  have p3 := mul_nonneg (neg_nonneg.mpr hA)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
      (sub_nonneg.mpr (hx.trans hy)))
  exact (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < y - x)).mp (by rw [e]; linarith)

theorem quadPos_sound {A B E x y : ℚ} (h : Cell.quadPos A B E x y = true) {z : ℝ}
    (hx : (x : ℝ) ≤ z) (hy : z ≤ y) : 0 < (A : ℝ) * z ^ 2 + B * z + E := by
  simp only [Cell.quadPos, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1' := (Rat.cast_lt (K := ℝ)).mpr h1
  have h2' := (Rat.cast_lt (K := ℝ)).mpr h2
  push_cast at h1' h2'
  rcases le_or_gt (A : ℝ) 0 with hA | hA
  · exact concave_pos hA h1' h2' hx hy
  have hxz := sub_nonneg.mpr hx
  have hzy := sub_nonneg.mpr hy
  rcases h3 with ((h3 | h3) | h3) | h3
  · exact absurd (by exact_mod_cast h3 : (A : ℝ) ≤ 0) (not_le.mpr hA)
  · have h3' := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast at h3'
    nlinarith [mul_nonneg hxz (by linarith : (0 : ℝ) ≤ 2 * A * x + B),
      mul_nonneg hA.le (sq_nonneg (z - x))]
  · have h3' := (Rat.cast_le (K := ℝ)).mpr h3
    push_cast at h3'
    nlinarith [mul_nonneg hzy (by linarith : (0 : ℝ) ≤ -(2 * A * y + B)),
      mul_nonneg hA.le (sq_nonneg (y - z))]
  · have h3' := (Rat.cast_lt (K := ℝ)).mpr h3
    push_cast at h3'
    have e : 4 * (A : ℝ) * (A * z ^ 2 + B * z + E) =
        (2 * A * z + B) ^ 2 + (4 * A * E - B ^ 2) := by ring
    exact (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < 4 * A)).mp
      (by rw [e]; linarith [sq_nonneg (2 * A * z + B)])

end DHK4.Shoulder
