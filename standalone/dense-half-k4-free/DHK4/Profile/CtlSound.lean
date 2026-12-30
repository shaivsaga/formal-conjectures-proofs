module

public import DHK4.Profile.CheckInt
public import DHK4.Profile.PhiCheck

/-! # The integer controls are positive multiples of `Ctl` -/

@[expose] public section

namespace DHK4.Profile.Ck
open DHK4.Cover DenseHalfK4Free

theorem nn_iff {x : ℤ} : nn x = true ↔ 0 ≤ x := by
  cases x with
  | ofNat n => simp [nn]
  | negSucc n => simp [nn]
theorem ps_iff {x : ℤ} : ps x = true ↔ 0 < x := by
  cases x with
  | ofNat n => simp only [ps, Nat.ble_eq, Int.ofNat_eq_natCast]; omega
  | negSucc n =>
    have := Int.negSucc_lt_zero n
    simp only [ps, Bool.false_eq_true, false_iff]; omega

theorem F_eq : FVal = 151 / 12996 := by norm_num [FVal, cExt]
theorem c_eq : (cExt : ℝ) = 850 / 12996 := by norm_num [cExt]

def R4.at (k : R4) (n : Fin 4) : ℤ := ![k.a, k.b, k.c, k.d] n
def R12.at (k : R12) (m : Fin 3) : R4 := ![k.x, k.y, k.z] m

variable {r b s z A B V h e g u v : ℤ} {r' b' s' z' A' B' V' h' e' g' u' v' : ℝ} {kind : ℕ}

theorem wI_spec (hh : (h : ℝ) = 4000000 * h') (he : (e : ℝ) = 4000000 * e') (hg : (g : ℝ) = 4000000 * g') :
    (wI kind h e g : ℝ) = 12996 * 4000000 ^ 3 * wv kind h' e' g' := by
  unfold wv
  rw [c_eq]
  rcases kind with _ | _ | _ | n
  · simp only [wI, ite_true]; push_cast; rw [hh]; ring
  · simp only [wI, ite_true, one_ne_zero, ite_false, zero_add]; push_cast; rw [hh, he, hg]; ring
  · norm_num [wI]; rw [hh, he, hg]; ring
  · have h0 : n + 1 + 1 + 1 ≠ 0 := by omega
    have h1 : n + 1 + 1 + 1 ≠ 1 := by omega
    have h2 : n + 1 + 1 + 1 ≠ 2 := by omega
    simp only [wI, h0, h1, h2, ite_false]; push_cast; rw [hh, he, hg]; ring

theorem cub_spec {w : ℤ} (hr : (r : ℝ) = 4000000 * r') (hb : (b : ℝ) = 4000000 * b') (hs : (s : ℝ) = 4000000 * s')
    (hz : (z : ℝ) = 4000000 * z') (hA : (A : ℝ) = 4000000 * A') (hB : (B : ℝ) = 4000000 * B') (hV : (V : ℝ) = 4000000 * V')
    (hh : (h : ℝ) = 4000000 * h') (he : (e : ℝ) = 4000000 * e') (hg : (g : ℝ) = 4000000 * g')
    (hw : (w : ℝ) = 12996 * 4000000 ^ 3 * wv kind h' e' g') (P : ℝ) :
    30661410816000000000000000000000000000000000000000000000000000000 * PhiH r' b' s' z' A' B' V' kind h' e' g' P =
      ((cub r b s z A B V w h e g).a : ℝ) + (cub r b s z A B V w h e g).b * (4000000 * P)
        + (cub r b s z A B V w h e g).c * (4000000 * P) ^ 2 + (cub r b s z A B V w h e g).d * (4000000 * P) ^ 3 := by
  unfold PhiH Up Jm Im KK
  rw [F_eq]
  generalize wv kind h' e' g' = w0 at hw ⊢
  simp only [cub]
  push_cast
  rw [hr, hb, hs, hz, hA, hB, hV, hh, he, hg, hw]
  ring

theorem bern_spec {k : R4} {f : ℝ → ℝ} (hu : (u : ℝ) = 4000000 * u') (hv : (v : ℝ) = 4000000 * v')
    (hf : ∀ P, 30661410816000000000000000000000000000000000000000000000000000000 * f P = (k.a : ℝ) + k.b * (4000000 * P) + k.c * (4000000 * P) ^ 2 + k.d * (4000000 * P) ^ 3) (n : Fin 4) :
    ((bern k u v).at n : ℝ) = 3 * 30661410816000000000000000000000000000000000000000000000000000000 * ctl3 f u' v' n := by
  have h0 := hf u'
  have h1 := hf (gpt 3 u' v' 1)
  have h2 := hf (gpt 3 u' v' 2)
  have h3 := hf v'
  fin_cases n
  · simp only [bern, R4.at, ctl3, Fin.zero_eta, Matrix.cons_val]
    push_cast; rw [hu]; linear_combination (-3) * h0
  · simp only [bern, R4.at, ctl3, Fin.mk_one, Matrix.cons_val]
    push_cast; rw [hu, hv]
    have e : 3 * 30661410816000000000000000000000000000000000000000000000000000000 * ((18 * f (gpt 3 u' v' 1) - 9 * f (gpt 3 u' v' 2) - 5 * f u' + 2 * f v') / 6)
      = (18 * (30661410816000000000000000000000000000000000000000000000000000000 * f (gpt 3 u' v' 1)) - 9 * (30661410816000000000000000000000000000000000000000000000000000000 * f (gpt 3 u' v' 2)) - 5 * (30661410816000000000000000000000000000000000000000000000000000000 * f u') + 2 * (30661410816000000000000000000000000000000000000000000000000000000 * f v')) / 2 := by
      ring
    rw [e, h0, h1, h2, h3]; unfold gpt; push_cast; ring
  · simp only [bern, R4.at, ctl3, Fin.reduceFinMk, Matrix.cons_val]
    push_cast; rw [hu, hv]
    have e : 3 * 30661410816000000000000000000000000000000000000000000000000000000 * ((18 * f (gpt 3 u' v' 2) - 9 * f (gpt 3 u' v' 1) - 5 * f v' + 2 * f u') / 6)
      = (18 * (30661410816000000000000000000000000000000000000000000000000000000 * f (gpt 3 u' v' 2)) - 9 * (30661410816000000000000000000000000000000000000000000000000000000 * f (gpt 3 u' v' 1)) - 5 * (30661410816000000000000000000000000000000000000000000000000000000 * f v') + 2 * (30661410816000000000000000000000000000000000000000000000000000000 * f u')) / 2 := by
      ring
    rw [e, h0, h1, h2, h3]; unfold gpt; push_cast; ring
  · simp only [bern, R4.at, ctl3, Fin.reduceFinMk, Matrix.cons_val]
    push_cast; rw [hv]; linear_combination (-3) * h3

theorem lift2_spec {k0 k1 k2 : R4} {f : ℝ → ℝ} {c a a1 : ℝ} {n : Fin 4}
    (h0 : (k0.at n : ℝ) = c * f a) (h1 : (k1.at n : ℝ) = c * f (gpt 2 a a1 1)) (h2 : (k2.at n : ℝ) = c * f a1)
    (m : Fin 3) : ((((lift2 k0 k1 k2).at m).at n : ℤ) : ℝ) = 2 * c * ctl2 f a a1 m := by
  have g0 : ((lift2 k0 k1 k2).at 0).at n = 2 * k0.at n := by fin_cases n <;> rfl
  have g1 : ((lift2 k0 k1 k2).at 1).at n = 4 * k1.at n - (k0.at n + k2.at n) := by fin_cases n <;> rfl
  have g2 : ((lift2 k0 k1 k2).at 2).at n = 2 * k2.at n := by fin_cases n <;> rfl
  fin_cases m
  · change ((((lift2 k0 k1 k2).at 0).at n : ℤ) : ℝ) = 2 * c * f a
    rw [g0]; push_cast; rw [h0]; ring
  · change ((((lift2 k0 k1 k2).at 1).at n : ℤ) : ℝ) = 2 * c * (2 * f (gpt 2 a a1 1) - (f a + f a1) / 2)
    rw [g1]; push_cast; rw [h0, h1, h2]; ring
  · change ((((lift2 k0 k1 k2).at 2).at n : ℤ) : ℝ) = 2 * c * f a1
    rw [g2]; push_cast; rw [h2]; ring

theorem pos512_spec {a b c d f : R12} (H : pos512 a b c d f = true) (m : Fin 3) (n : Fin 4) :
    pos5 ((a.at m).at n) ((b.at m).at n) ((c.at m).at n) ((d.at m).at n) ((f.at m).at n) = true := by
  simp only [pos512, pos54, Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨x0, x1⟩, x2⟩, x3⟩, ⟨⟨y0, y1⟩, y2⟩, y3⟩, ⟨⟨z0, z1⟩, z2⟩, z3⟩ := H
  fin_cases m <;> fin_cases n
  exacts [x0, x1, x2, x3, y0, y1, y2, y3, z0, z1, z2, z3]

theorem pos5_spec {q0 q1 q2 q3 q4 : ℤ} (H : pos5 q0 q1 q2 q3 q4 = true) {f : ℝ → ℝ} {c a a1 : ℝ} (hc : 0 < c)
    (h0 : (q0 : ℝ) = c * f a) (h1 : (q1 : ℝ) = c * f (gpt 4 a a1 1)) (h2 : (q2 : ℝ) = c * f (gpt 4 a a1 2))
    (h3 : (q3 : ℝ) = c * f (gpt 4 a a1 3)) (h4 : (q4 : ℝ) = c * f a1) (i : Fin 5) : 0 < ctl4 f a a1 i := by
  simp only [pos5, Bool.and_eq_true, ps_iff] at H
  obtain ⟨⟨⟨⟨p0, p1⟩, p2⟩, p3⟩, p4⟩ := H
  have p0 : (0 : ℝ) < q0 := by exact_mod_cast p0
  have p1 : (0 : ℝ) < 144 * q1 + 48 * q3 - 39 * q0 - 108 * q2 - 9 * q4 := by exact_mod_cast p1
  have p2 : (0 : ℝ) < 26 * q0 + 240 * q2 + 26 * q4 - 128 * q1 - 128 * q3 := by exact_mod_cast p2
  have p3 : (0 : ℝ) < 48 * q1 + 144 * q3 - 9 * q0 - 108 * q2 - 39 * q4 := by exact_mod_cast p3
  have p4 : (0 : ℝ) < q4 := by exact_mod_cast p4
  rw [h0, h1, h2, h3, h4] at p1 p2 p3
  rw [h0] at p0
  rw [h4] at p4
  refine pos_of_mul_pos_right (a := c) ?_ hc.le
  fin_cases i
  · exact p0
  · simp only [ctl4, Fin.mk_one, Matrix.cons_val]; linarith
  · simp only [ctl4, Fin.reduceFinMk, Matrix.cons_val]; linarith
  · simp only [ctl4, Fin.reduceFinMk, Matrix.cons_val]; linarith
  · exact p4

theorem four {x : ℤ} {x' : ℝ} (hx : (x : ℝ) = 1000000 * x') : ((4 * x : ℤ) : ℝ) = 4000000 * x' := by
  push_cast; rw [hx]; ring

/-- `PhiH` after the controls in `p` and `G`. -/
noncomputable def inner (g G p0 p1 r b s z A B V : ℝ) (kind : ℕ) (m : Fin 3) (n : Fin 4) (e h : ℝ) : ℝ :=
  ctl2 (fun G => ctl3 (fun p => PhiH r b s z A B V kind h e G p) p0 p1 n) g G m

theorem signE_spec {l h1 G p0 p1 : ℤ} {l' h1' G' p0' p1' : ℝ}
    (hr : (r : ℝ) = 1000000 * r') (hb : (b : ℝ) = 1000000 * b') (hs : (s : ℝ) = 1000000 * s')
    (hz : (z : ℝ) = 1000000 * z') (hA : (A : ℝ) = 1000000 * A') (hB : (B : ℝ) = 1000000 * B') (hV : (V : ℝ) = 1000000 * V')
    (hl : (l : ℝ) = 1000000 * l') (hh1 : (h1 : ℝ) = 1000000 * h1') (he : (e : ℝ) = 1000000 * e')
    (hg : (g : ℝ) = 1000000 * g') (hG : (G : ℝ) = 1000000 * G') (hp0 : (p0 : ℝ) = 1000000 * p0') (hp1 : (p1 : ℝ) = 1000000 * p1')
    (H : signE (4 * r) (4 * b) (4 * s) (4 * z) (4 * A) (4 * B) (4 * V) kind l h1 g G p0 p1 e = true)
    (i : Fin 5) (m : Fin 3) (n : Fin 4) :
    0 < ctl4 (inner g' G' p0' p1' r' b' s' z' A' B' V' kind m n e') l' h1' i := by
  have key : ∀ (y : ℤ) (y' : ℝ), (y : ℝ) = 4000000 * y' →
      ((((row (4 * r) (4 * b) (4 * s) (4 * z) (4 * A) (4 * B) (4 * V) kind (4 * p0) (4 * p1) (4 * g)
        (2 * (g + G)) (4 * G) (4 * e) y).at m).at n : ℤ) : ℝ)
        = 2 * (3 * 30661410816000000000000000000000000000000000000000000000000000000) * inner g' G' p0' p1' r' b' s' z' A' B' V' kind m n e' y' := by
    intro y y' hy
    have hval : ∀ (x : ℤ) (x' : ℝ), (x : ℝ) = 4000000 * x' →
        ((val (4 * r) (4 * b) (4 * s) (4 * z) (4 * A) (4 * B) (4 * V) kind (4 * p0) (4 * p1) y (4 * e) x).at n : ℝ)
          = 3 * 30661410816000000000000000000000000000000000000000000000000000000 * ctl3 (fun p => PhiH r' b' s' z' A' B' V' kind y' e' x' p) p0' p1' n := fun x x' hx =>
      bern_spec (four hp0) (four hp1) (cub_spec (four hr) (four hb) (four hs) (four hz) (four hA) (four hB)
        (four hV) hy (four he) hx (wI_spec hy (four he) hx)) n
    exact lift2_spec (f := fun G => ctl3 (fun p => PhiH r' b' s' z' A' B' V' kind y' e' G p) p0' p1' n)
      (hval _ _ (four hg)) (hval _ _ (by unfold gpt; push_cast; rw [hg, hG]; ring)) (hval _ _ (four hG)) m
  exact pos5_spec (pos512_spec H m n) (by norm_num) (key _ _ (four hl))
    (key _ _ (by unfold gpt; push_cast; rw [hl, hh1]; ring))
    (key _ _ (by unfold gpt; push_cast; rw [hl, hh1]; ring))
    (key _ _ (by unfold gpt; push_cast; rw [hl, hh1]; ring)) (key _ _ (four hh1)) i

theorem signs_spec {l h1 E G p0 p1 : ℤ} {l' h1' E' G' p0' p1' : ℝ}
    (hr : (r : ℝ) = 1000000 * r') (hb : (b : ℝ) = 1000000 * b') (hs : (s : ℝ) = 1000000 * s')
    (hz : (z : ℝ) = 1000000 * z') (hA : (A : ℝ) = 1000000 * A') (hB : (B : ℝ) = 1000000 * B') (hV : (V : ℝ) = 1000000 * V')
    (hl : (l : ℝ) = 1000000 * l') (hh1 : (h1 : ℝ) = 1000000 * h1') (he : (e : ℝ) = 1000000 * e') (hE : (E : ℝ) = 1000000 * E')
    (hg : (g : ℝ) = 1000000 * g') (hG : (G : ℝ) = 1000000 * G') (hp0 : (p0 : ℝ) = 1000000 * p0') (hp1 : (p1 : ℝ) = 1000000 * p1')
    (H : signs l h1 e E g G p0 p1 r b s z A B V kind = true) (i : Fin 5) (j : Fin 2) (m : Fin 3) (n : Fin 4) :
    0 < Ctl l' h1' e' E' g' G' p0' p1' r' b' s' z' A' B' V' kind i j m n := by
  simp only [signs, Bool.and_eq_true] at H
  fin_cases j
  · exact signE_spec hr hb hs hz hA hB hV hl hh1 he hg hG hp0 hp1 H.1 i m n
  · exact signE_spec hr hb hs hz hA hB hV hl hh1 hE hg hG hp0 hp1 H.2 i m n

end DHK4.Profile.Ck
