module

public import DHK4.Profile.CellFalse
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # `Φ > 0` on a cell from finitely many Bernstein controls, PROFILE section 5

`h Φ` has degrees at most 4, 1, 2, 3 in `h, ε, G, p`. Its values on the `5 × 2 × 3 × 4` grid give the
120 Bernstein controls. If all are positive then `Φ > 0` on the closed cell. -/

@[expose] public section

namespace DHK4.Profile
open DenseHalfK4Free DHK4.Cover
open Polynomial

/-! ## Functions that are polynomials of bounded degree -/

def PolyD (d : ℕ) (f : ℝ → ℝ) : Prop := ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ x, f x = P.eval x

namespace PolyD
theorem const (d : ℕ) (c : ℝ) : PolyD d fun _ => c := ⟨C c, by simp, fun x => by simp⟩
theorem var (d : ℕ) : PolyD (d + 1) fun x => x := ⟨X, by simp, fun x => by simp⟩
theorem add {d : ℕ} {f g : ℝ → ℝ} (hf : PolyD d f) (hg : PolyD d g) : PolyD d fun x => f x + g x := by
  obtain ⟨P, hP, hP'⟩ := hf; obtain ⟨Q, hQ, hQ'⟩ := hg
  exact ⟨P + Q, natDegree_add_le_of_degree_le hP hQ, fun x => by simp only [hP', hQ', eval_add]⟩
theorem mul {a b : ℕ} {f g : ℝ → ℝ} (hf : PolyD a f) (hg : PolyD b g) :
    PolyD (a + b) fun x => f x * g x := by
  obtain ⟨P, hP, hP'⟩ := hf; obtain ⟨Q, hQ, hQ'⟩ := hg
  exact ⟨P * Q, natDegree_mul_le_of_le hP hQ, fun x => by simp only [hP', hQ', eval_mul]⟩
theorem mono {a b : ℕ} {f : ℝ → ℝ} (hf : PolyD a f) (h : a ≤ b) : PolyD b f :=
  hf.imp fun _ hP => ⟨hP.1.trans h, hP.2⟩
theorem smul {d : ℕ} {f : ℝ → ℝ} (c : ℝ) (hf : PolyD d f) : PolyD d fun x => c * f x :=
  ((const 0 c).mul hf).mono (by omega)
theorem mulc {d : ℕ} {f : ℝ → ℝ} (hf : PolyD d f) (c : ℝ) : PolyD d fun x => f x * c :=
  (hf.mul (const 0 c)).mono (by omega)
theorem sub {d : ℕ} {f g : ℝ → ℝ} (hf : PolyD d f) (hg : PolyD d g) : PolyD d fun x => f x - g x := by
  have := hf.add (hg.smul (-1))
  convert this using 2; ring
theorem divc {d : ℕ} {f : ℝ → ℝ} (hf : PolyD d f) (c : ℝ) : PolyD d fun x => f x / c := by
  simpa only [div_eq_mul_inv] using hf.mulc c⁻¹

theorem coeffs {d : ℕ} {f : ℝ → ℝ} (hf : PolyD d f) :
    ∃ c : ℕ → ℝ, ∀ x, f x = ∑ i ∈ Finset.range (d + 1), c i * x ^ i := by
  obtain ⟨P, hP, hP'⟩ := hf
  exact ⟨P.coeff, fun x => by rw [hP', eval_eq_sum_range' (Nat.lt_succ_of_le hP)]⟩
end PolyD

/-! ## Bernstein controls from values on an equally spaced grid -/

/-- The `i`-th of the points dividing `[a, b]` in `d` parts. -/
noncomputable def gpt (d : ℕ) (a b : ℝ) (i : ℕ) : ℝ := ((d - i) * a + i * b) / d

noncomputable def ctl1 (f : ℝ → ℝ) (a b : ℝ) (j : Fin 2) : ℝ := ![f a, f b] j
noncomputable def ctl2 (f : ℝ → ℝ) (a b : ℝ) (j : Fin 3) : ℝ :=
  ![f a, 2 * f (gpt 2 a b 1) - (f a + f b) / 2, f b] j
noncomputable def ctl3 (f : ℝ → ℝ) (a b : ℝ) (j : Fin 4) : ℝ :=
  ![f a, (18 * f (gpt 3 a b 1) - 9 * f (gpt 3 a b 2) - 5 * f a + 2 * f b) / 6,
    (18 * f (gpt 3 a b 2) - 9 * f (gpt 3 a b 1) - 5 * f b + 2 * f a) / 6, f b] j
noncomputable def ctl4 (f : ℝ → ℝ) (a b : ℝ) (j : Fin 5) : ℝ :=
  ![f a, (144 * f (gpt 4 a b 1) + 48 * f (gpt 4 a b 3) - 39 * f a - 108 * f (gpt 4 a b 2) - 9 * f b) / 36,
    (26 * f a + 240 * f (gpt 4 a b 2) + 26 * f b - 128 * f (gpt 4 a b 1) - 128 * f (gpt 4 a b 3)) / 36,
    (48 * f (gpt 4 a b 1) + 144 * f (gpt 4 a b 3) - 9 * f a - 108 * f (gpt 4 a b 2) - 39 * f b) / 36,
    f b] j

theorem exists_param {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ x = (1 - u) * a + u * b := by
  rcases (h1.trans h2).eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hba : 0 < b - a := by linarith
    refine ⟨(x - a) / (b - a), div_nonneg (by linarith) hba.le, (div_le_one hba).mpr (by linarith), ?_⟩
    field_simp; ring

theorem bern1 {f : ℝ → ℝ} (hf : PolyD 1 f) {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b)
    (h : ∀ j, 0 < ctl1 f a b j) : 0 < f x := by
  obtain ⟨c, hc⟩ := hf.coeffs
  obtain ⟨u, u0, u1, rfl⟩ := exists_param h1 h2
  have e : f ((1 - u) * a + u * b) = (1 - u) * ctl1 f a b 0 + u * ctl1 f a b 1 := by
    simp only [ctl1, Matrix.cons_val, hc, Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [e]
  have v0 : 0 ≤ 1 - u := by linarith
  rcases u0.eq_or_lt with g | g
  · rw [← g]; linarith [h 0]
  · have := mul_nonneg v0 (h 0).le; have := mul_pos g (h 1); linarith

theorem bern2 {f : ℝ → ℝ} (hf : PolyD 2 f) {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b)
    (h : ∀ j, 0 < ctl2 f a b j) : 0 < f x := by
  obtain ⟨c, hc⟩ := hf.coeffs
  obtain ⟨u, u0, u1, rfl⟩ := exists_param h1 h2
  have e : f ((1 - u) * a + u * b) = (1 - u) ^ 2 * ctl2 f a b 0 + 2 * (1 - u) * u * ctl2 f a b 1
      + u ^ 2 * ctl2 f a b 2 := by
    simp only [ctl2, gpt, Matrix.cons_val, hc, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  rw [e]
  have v0 : 0 ≤ 1 - u := by linarith
  rcases u0.eq_or_lt with g | g
  · rw [← g]; linarith [h 0]
  · have a0 := mul_nonneg (pow_nonneg v0 2) (h 0).le
    have a1 := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two v0) u0) (h 1).le
    have a2 := mul_pos (pow_pos g 2) (h 2)
    linarith

theorem bern3 {f : ℝ → ℝ} (hf : PolyD 3 f) {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b)
    (h : ∀ j, 0 < ctl3 f a b j) : 0 < f x := by
  obtain ⟨c, hc⟩ := hf.coeffs
  obtain ⟨u, u0, u1, rfl⟩ := exists_param h1 h2
  have e : f ((1 - u) * a + u * b) = (1 - u) ^ 3 * ctl3 f a b 0 + 3 * ((1 - u) ^ 2 * u) * ctl3 f a b 1
      + 3 * ((1 - u) * u ^ 2) * ctl3 f a b 2 + u ^ 3 * ctl3 f a b 3 := by
    simp only [ctl3, gpt, Matrix.cons_val, hc, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  rw [e]
  have v0 : 0 ≤ 1 - u := by linarith
  rcases u0.eq_or_lt with g | g
  · rw [← g]; linarith [h 0]
  · have a0 := mul_nonneg (pow_nonneg v0 3) (h 0).le
    have a1 := mul_nonneg (mul_nonneg zero_le_three (mul_nonneg (pow_nonneg v0 2) u0)) (h 1).le
    have a2 := mul_nonneg (mul_nonneg zero_le_three (mul_nonneg v0 (pow_nonneg u0 2))) (h 2).le
    have a3 := mul_pos (pow_pos g 3) (h 3)
    linarith

theorem bern4 {f : ℝ → ℝ} (hf : PolyD 4 f) {a b x : ℝ} (h1 : a ≤ x) (h2 : x ≤ b)
    (h : ∀ j, 0 < ctl4 f a b j) : 0 < f x := by
  obtain ⟨c, hc⟩ := hf.coeffs
  obtain ⟨u, u0, u1, rfl⟩ := exists_param h1 h2
  have e : f ((1 - u) * a + u * b) = (1 - u) ^ 4 * ctl4 f a b 0 + 4 * ((1 - u) ^ 3 * u) * ctl4 f a b 1
      + 6 * ((1 - u) ^ 2 * u ^ 2) * ctl4 f a b 2 + 4 * ((1 - u) * u ^ 3) * ctl4 f a b 3
      + u ^ 4 * ctl4 f a b 4 := by
    simp only [ctl4, gpt, Matrix.cons_val, hc, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  rw [e]
  have v0 : 0 ≤ 1 - u := by linarith
  rcases u0.eq_or_lt with g | g
  · rw [← g]; linarith [h 0]
  · have a0 := mul_nonneg (pow_nonneg v0 4) (h 0).le
    have a1 := mul_nonneg (mul_nonneg zero_le_four (mul_nonneg (pow_nonneg v0 3) u0)) (h 1).le
    have a2 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6)
      (mul_nonneg (pow_nonneg v0 2) (pow_nonneg u0 2))) (h 2).le
    have a3 := mul_nonneg (mul_nonneg zero_le_four (mul_nonneg v0 (pow_nonneg u0 3))) (h 3).le
    have a4 := mul_pos (pow_pos g 4) (h 4)
    linarith

/-! Controls of a family of polynomials are polynomials in the parameter. -/

theorem ctl1_poly {d : ℕ} {F : ℝ → ℝ → ℝ} (hF : ∀ y, PolyD d fun x => F x y) (a b : ℝ) (j : Fin 2) :
    PolyD d fun x => ctl1 (F x) a b j := by
  fin_cases j
  exacts [hF a, hF b]

theorem ctl2_poly {d : ℕ} {F : ℝ → ℝ → ℝ} (hF : ∀ y, PolyD d fun x => F x y) (a b : ℝ) (j : Fin 3) :
    PolyD d fun x => ctl2 (F x) a b j := by
  fin_cases j
  exacts [hF a, ((hF _).smul 2).sub (((hF a).add (hF b)).divc 2), hF b]

theorem ctl3_poly {d : ℕ} {F : ℝ → ℝ → ℝ} (hF : ∀ y, PolyD d fun x => F x y) (a b : ℝ) (j : Fin 4) :
    PolyD d fun x => ctl3 (F x) a b j := by
  fin_cases j
  exacts [hF a, ((((hF _).smul 18).sub ((hF _).smul 9)).sub ((hF a).smul 5) |>.add ((hF b).smul 2)).divc 6,
    ((((hF _).smul 18).sub ((hF _).smul 9)).sub ((hF b).smul 5) |>.add ((hF a).smul 2)).divc 6, hF b]

/-! ## The numerator `h Φ` -/

noncomputable def PhiH (r b s z A B V : ℝ) (kind : ℕ) (h e G p : ℝ) : ℝ :=
  h * ((2 * s + (h - 1 / 2)) * Im h e G p - s ^ 2 * p - Jm h p b s * Up h e G p z (wv kind h e G)
    - ((1 - h) - p) * (KK e r + G * A + V) + G * B * (2 * wv kind h e G - Im h e G p)
    - (1 - b) * (p * KK e r)) - (1 - b) * (G * (p * r - Im h e G p))

theorem PhiH_eq {r b s z A B V : ℝ} {kind : ℕ} {h e G p : ℝ} (hh : 0 < h) :
    PhiH r b s z A B V kind h e G p = h * Phi r b s z A B V (wv kind h e G) h e G p := by
  have : (1 - b) * (G * (p * r - Im h e G p)) =
      h * ((1 - b) * (G * (p * r - Im h e G p) / h)) := by field_simp
  unfold PhiH Phi
  rw [this]; ring

section degrees
variable (r b s z A B V : ℝ) (kind : ℕ)

theorem wv_h (e G : ℝ) : PolyD 2 fun h => wv kind h e G := by
  unfold wv
  have hx : PolyD 1 fun x : ℝ => x := .var 0
  have h1 : PolyD 1 fun x : ℝ => 1 - x := (PolyD.const 1 1).sub hx
  have ha : PolyD 1 fun x : ℝ => x - 1 / 2 := hx.sub (.const 1 _)
  split_ifs
  · simpa only [pow_two] using (h1.mul h1).smul (4 * (cExt : ℝ))
  · exact (PolyD.const 2 _).add (ha.mul ((((hx.smul 4).mulc _).add (.const 1 _)).sub (.const 1 _)))
  · exact ((PolyD.const 1 G).add (((PolyD.const 1 e).sub ha).divc 2)).mono (by norm_num)
  · exact ((PolyD.const 2 (G + 1 / 2 + e)).sub (hx.mul ((PolyD.const 1 (3 / 2)).sub hx))).divc 2

theorem wv_e (h G : ℝ) : PolyD 1 fun e => wv kind h e G := by
  unfold wv
  have hx : PolyD 1 fun x : ℝ => x := .var 0
  have hc : PolyD 1 fun x : ℝ => (cExt : ℝ) - x / 2 := (PolyD.const 1 _).sub (hx.divc 2)
  split_ifs
  · exact .const 1 _
  · exact (PolyD.const 1 _).add
      ((((hc.smul (4 * h)).add ((hc.sub (.const 1 G)).smul 2)).sub (.const 1 _)).smul (h - 1 / 2))
  · exact (PolyD.const 1 G).add ((hx.sub (.const 1 _)).divc 2)
  · exact (((PolyD.const 1 (G + 1 / 2)).add hx).sub (.const 1 _)).divc 2

theorem wv_G (h e : ℝ) : PolyD 1 fun G => wv kind h e G := by
  unfold wv
  have hx : PolyD 1 fun x : ℝ => x := .var 0
  split_ifs
  · exact .const 1 _
  · exact (PolyD.const 1 _).add
      ((((PolyD.const 1 _).add (((PolyD.const 1 _).sub hx).smul 2)).sub (.const 1 _)).smul (h - 1 / 2))
  · exact hx.add (.const 1 _)
  · exact (((hx.add (.const 1 _)).add (.const 1 _)).sub (.const 1 _)).divc 2

theorem PhiH_h (e G p : ℝ) : PolyD 4 fun h => PhiH r b s z A B V kind h e G p := by
  have hx : PolyD 1 fun x : ℝ => x := .var 0
  have h1 : PolyD 1 fun x : ℝ => 1 - x := (PolyD.const 1 1).sub hx
  have ha : PolyD 1 fun x : ℝ => x - 1 / 2 := hx.sub (.const 1 _)
  have hI : PolyD 1 fun h => Im h e G p := (PolyD.const 1 (e + G)).sub (ha.mulc p)
  have hw := wv_h kind e G
  have hJ : PolyD 1 fun h => Jm h p b s :=
    (((PolyD.const 1 s).add ha).smul (2 * b)).add (.const 1 _)
  have hU : PolyD 2 fun h => Up h e G p z (wv kind h e G) := by
    unfold Up
    refine ((PolyD.const 2 _).add ((hI.sub (((h1.smul 2).mulc p).divc 3)).smul z |>.mono (by norm_num))).add ?_
    have h2 : PolyD 2 fun x : ℝ => (1 - x) ^ 2 := by simpa only [pow_two] using h1.mul h1
    exact ((h2.divc 3).sub hw).smul (z ^ 2)
  unfold PhiH
  have m3 : ∀ {d : ℕ} {f : ℝ → ℝ}, d ≤ 3 → PolyD d f → PolyD 3 f := fun h g => g.mono h
  refine (hx.mul (b := 3) ?_).sub (((((PolyD.const 1 (p * r)).sub hI).smul G).smul (1 - b)).mono (by norm_num))
  refine ((((?_ : PolyD 3 _).sub (.const 3 _)).sub (hJ.mul hU)).sub ?_ |>.add ?_).sub (.const 3 _)
  · exact m3 (by norm_num) (((PolyD.const 1 (2 * s)).add ha).mul hI)
  · exact m3 (by norm_num) ((h1.sub (.const 1 p)).mulc _)
  · exact m3 (by norm_num) (((hw.smul 2).sub (hI.mono (by norm_num))).smul (G * B))

theorem PhiH_e (h G p : ℝ) : PolyD 1 fun e => PhiH r b s z A B V kind h e G p := by
  have hx : PolyD 1 fun x : ℝ => x := .var 0
  have hI : PolyD 1 fun e => Im h e G p := (hx.add (.const 1 G)).sub (.const 1 _)
  have hK : PolyD 1 fun e => KK e r := (hx.divc 2).sub (.const 1 _)
  have hw := wv_e kind h G
  have hU : PolyD 1 fun e => Up h e G p z (wv kind h e G) :=
    ((PolyD.const 1 _).add ((hI.sub (.const 1 _)).smul z)).add (((PolyD.const 1 _).sub hw).smul (z ^ 2))
  unfold PhiH
  exact ((((((hI.smul (2 * s + (h - 1 / 2))).sub (.const 1 _)).sub (hU.smul (Jm h p b s))).sub
    (((hK.add (.const 1 _)).add (.const 1 _)).smul ((1 - h) - p))).add
    (((hw.smul 2).sub hI).smul (G * B))).sub ((hK.smul p).smul (1 - b))).smul h |>.sub
    ((((PolyD.const 1 _).sub hI).smul G).smul (1 - b))

theorem PhiH_G (h e p : ℝ) : PolyD 2 fun G => PhiH r b s z A B V kind h e G p := by
  have hx : PolyD 1 fun x : ℝ => x := .var 0
  have hI : PolyD 1 fun G => Im h e G p := ((PolyD.const 1 e).add hx).sub (.const 1 _)
  have hw := wv_G kind h e
  have hU : PolyD 1 fun G => Up h e G p z (wv kind h e G) :=
    ((PolyD.const 1 _).add ((hI.sub (.const 1 _)).smul z)).add (((PolyD.const 1 _).sub hw).smul (z ^ 2))
  have m2 : ∀ {f : ℝ → ℝ}, PolyD 1 f → PolyD 2 f := fun g => g.mono (by norm_num)
  unfold PhiH
  exact ((((((m2 (hI.smul (2 * s + (h - 1 / 2)))).sub (.const 2 _)).sub (m2 (hU.smul (Jm h p b s)))).sub
    (m2 ((((PolyD.const 1 _).add (hx.mulc A)).add (.const 1 _)).smul ((1 - h) - p)))).add
    ((hx.mulc B).mul ((hw.smul 2).sub hI))).sub (.const 2 _)).smul h |>.sub
    ((hx.mul ((PolyD.const 1 _).sub hI)).smul (1 - b))

theorem PhiH_p (h e G : ℝ) : PolyD 3 fun p => PhiH r b s z A B V kind h e G p := by
  have hx : PolyD 1 fun x : ℝ => x := .var 0
  have hI : PolyD 1 fun p => Im h e G p := (PolyD.const 1 (e + G)).sub (hx.smul (h - 1 / 2))
  have hJ : PolyD 1 fun p => Jm h p b s := (PolyD.const 1 _).add ((hx.smul (b ^ 2)).divc 3)
  have h2 : PolyD 2 fun x : ℝ => x ^ 2 := by simpa only [pow_two] using hx.mul hx
  have hU : PolyD 2 fun p => Up h e G p z (wv kind h e G) :=
    ((h2.divc 3).add (((hI.sub ((hx.smul (2 * (1 - h))).divc 3)).smul z).mono (by norm_num))).add (.const 2 _)
  have m3 : ∀ {f : ℝ → ℝ}, PolyD 1 f → PolyD 3 f := fun g => g.mono (by norm_num)
  unfold PhiH
  exact ((((((m3 (hI.smul (2 * s + (h - 1 / 2)))).sub (m3 (hx.smul (s ^ 2)))).sub (hJ.mul hU)).sub
    (m3 (((PolyD.const 1 (1 - h)).sub hx).mulc _))).add
    (m3 (((PolyD.const 1 _).sub hI).smul (G * B)))).sub (m3 ((hx.mulc _).smul (1 - b)))).smul h |>.sub
    (m3 ((((hx.mulc r).sub hI).smul G).smul (1 - b)))

end degrees

/-- The 120 controls of `h Φ` on a cell: closed rational expressions of its ends and the witnesses. -/
noncomputable def Ctl (l h1 e E g G1 p0 p1 r b s z A B V : ℝ) (kind : ℕ)
    (i : Fin 5) (j : Fin 2) (m : Fin 3) (n : Fin 4) : ℝ :=
  ctl4 (fun h => ctl1 (fun ε => ctl2 (fun G => ctl3 (fun p =>
    PhiH r b s z A B V kind h ε G p) p0 p1 n) g G1 m) e E j) l h1 i

theorem phi_pos_of_ctl {l h1 e E g G1 p0 p1 r b s z A B V : ℝ} {kind : ℕ} (hl : 0 < l)
    (hC : ∀ i j m n, 0 < Ctl l h1 e E g G1 p0 p1 r b s z A B V kind i j m n)
    (h ε G p : ℝ) (a1 : l ≤ h) (a2 : h ≤ h1) (a3 : e ≤ ε) (a4 : ε ≤ E) (a5 : g ≤ G) (a6 : G ≤ G1)
    (a7 : p0 ≤ p) (a8 : p ≤ p1) : 0 < Phi r b s z A B V (wv kind h ε G) h ε G p := by
  have key : 0 < PhiH r b s z A B V kind h ε G p := by
    refine bern3 (PhiH_p r b s z A B V kind h ε G) a7 a8 fun n => ?_
    refine bern2 (f := fun G => ctl3 (fun p => PhiH r b s z A B V kind h ε G p) p0 p1 n)
      (ctl3_poly (fun p => PhiH_G r b s z A B V kind h ε p) p0 p1 n) a5 a6 fun m => ?_
    refine bern1 (f := fun ε => ctl2 (fun G => ctl3 (fun p => PhiH r b s z A B V kind h ε G p) p0 p1 n) g G1 m)
      (ctl2_poly (fun G => ctl3_poly (fun p => PhiH_e r b s z A B V kind h G p) p0 p1 n) g G1 m) a3 a4
      fun j => ?_
    exact bern4 (f := fun h => ctl1 (fun ε => ctl2 (fun G => ctl3 (fun p =>
        PhiH r b s z A B V kind h ε G p) p0 p1 n) g G1 m) e E j)
      (ctl1_poly (fun ε => ctl2_poly (fun G => ctl3_poly (fun p => PhiH_h r b s z A B V kind ε G p) p0 p1 n)
        g G1 m) e E j) a1 a2 fun i => hC i j m n
  have hh : 0 < h := by linarith
  rw [PhiH_eq hh] at key
  exact pos_of_mul_pos_right key hh.le

/-- **The PROFILE cell theorem with finitely many rational conditions.** -/
theorem leaf_refutes_check {l h1 e E g G1 p0 p1 r b s z A B V : ℝ} {kind : ℕ}
    (L : Leaf l h1 e E g G1 r b s z A B V kind)
    (hC : ∀ i j m n, 0 < Ctl l h1 e E g G1 p0 p1 r b s z A B V kind i j m n) :
    CellRefutes l h1 e E g G1 p0 p1 :=
  leaf_refutes L (phi_pos_of_ctl L.l_pos hC)

end DHK4.Profile
