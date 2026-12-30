module

public import DHK4.Profile.CtlSound

/-! # Positivity of two variable polynomials from integer samples

A polynomial of degree `(6,3)` or `(3,2)` on the unit square is sampled on a grid, moved to Bernstein form with
integer weights, and tested with integers. -/

@[expose] public section

namespace DHK4.Cover.Cov
open DHK4.Profile.Ck

/-! ## Interpolation -/

/-- `f` is a polynomial of degree at most `d`. -/
def Dg (d : ℕ) (f : ℝ → ℝ) : Prop := ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ t, f t = p.eval t

theorem Dg.mono {a b : ℕ} {f : ℝ → ℝ} (h : Dg a f) (hab : a ≤ b) : Dg b f := by
  obtain ⟨p, h1, h2⟩ := h; exact ⟨p, h1.trans hab, h2⟩
theorem Dg.mul {a b : ℕ} {f g : ℝ → ℝ} (hf : Dg a f) (hg : Dg b g) : Dg (a + b) (fun t => f t * g t) := by
  obtain ⟨p, h1, h2⟩ := hf; obtain ⟨q, h3, h4⟩ := hg
  exact ⟨p * q, Polynomial.natDegree_mul_le.trans (add_le_add h1 h3), fun t => by dsimp only; rw [Polynomial.eval_mul, h2, h4]⟩
theorem Dg.add {a : ℕ} {f g : ℝ → ℝ} (hf : Dg a f) (hg : Dg a g) : Dg a (fun t => f t + g t) := by
  obtain ⟨p, h1, h2⟩ := hf; obtain ⟨q, h3, h4⟩ := hg
  exact ⟨p + q, Polynomial.natDegree_add_le_of_degree_le h1 h3, fun t => by dsimp only; rw [Polynomial.eval_add, h2, h4]⟩
theorem Dg.sub {a : ℕ} {f g : ℝ → ℝ} (hf : Dg a f) (hg : Dg a g) : Dg a (fun t => f t - g t) := by
  obtain ⟨p, h1, h2⟩ := hf; obtain ⟨q, h3, h4⟩ := hg
  exact ⟨p - q, (Polynomial.natDegree_sub_le_of_le h1 h3).trans (max_self a).le, fun t => by dsimp only; rw [Polynomial.eval_sub, h2, h4]⟩
theorem Dg.con (c : ℝ) (d : ℕ) : Dg d (fun _ => c) :=
  ⟨Polynomial.C c, by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun t => by rw [Polynomial.eval_C]⟩
theorem Dg.var : Dg 1 (fun t => t) := ⟨Polynomial.X, Polynomial.natDegree_X_le, fun t => by rw [Polynomial.eval_X]⟩
theorem Dg.lin (u v : ℝ) : Dg 1 (fun t => u + v * t) := (Dg.con u 1).add ((Dg.con v 0).mul Dg.var)

theorem interp2 {f : ℝ → ℝ} (h : Dg 2 f) (t : ℝ) :
    f t = (1 - t) ^ 2 * f 0 + t * (1 - t) * (4 * f (1 / 2) - f 0 - f 1) + t ^ 2 * f 1 := by
  obtain ⟨p, h1, h2⟩ := h
  have e : ∀ x, f x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 := fun x => by
    rw [h2, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  simp only [e]; ring

theorem interp3 {f : ℝ → ℝ} (h : Dg 3 f) (t : ℝ) :
    18 * f t = (1 - t) ^ 3 * (18 * f 0) + 3 * t * (1 - t) ^ 2 * (-15 * f 0 + 54 * f (1 / 3) - 27 * f (2 / 3) + 6 * f 1)
      + 3 * t ^ 2 * (1 - t) * (6 * f 0 - 27 * f (1 / 3) + 54 * f (2 / 3) - 15 * f 1) + t ^ 3 * (18 * f 1) := by
  obtain ⟨p, h1, h2⟩ := h
  have e : ∀ x, f x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 := fun x => by
    rw [h2, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  simp only [e]; ring

/-- Degree 6 Bernstein weights, times 600. -/
theorem interp6 {f : ℝ → ℝ} (h : Dg 6 f) (t : ℝ) :
    600 * f t = (1 - t) ^ 6 * (600 * f 0)
      + 6 * t * (1 - t) ^ 5 * (-870 * f 0 + 3600 * f (1 / 6) - 4500 * f (2 / 6) + 4000 * f (3 / 6) - 2250 * f (4 / 6) + 720 * f (5 / 6) - 100 * f 1)
      + 15 * t ^ 2 * (1 - t) ^ 4 * (908 * f 0 - 5328 * f (1 / 6) + 12060 * f (2 / 6) - 12320 * f (3 / 6) + 7380 * f (4 / 6) - 2448 * f (5 / 6) + 348 * f 1)
      + 20 * t ^ 3 * (1 - t) ^ 3 * (-681 * f 0 + 4536 * f (1 / 6) - 12555 * f (2 / 6) + 18000 * f (3 / 6) - 12555 * f (4 / 6) + 4536 * f (5 / 6) - 681 * f 1)
      + 15 * t ^ 4 * (1 - t) ^ 2 * (348 * f 0 - 2448 * f (1 / 6) + 7380 * f (2 / 6) - 12320 * f (3 / 6) + 12060 * f (4 / 6) - 5328 * f (5 / 6) + 908 * f 1)
      + 6 * t ^ 5 * (1 - t) * (-100 * f 0 + 720 * f (1 / 6) - 2250 * f (2 / 6) + 4000 * f (3 / 6) - 4500 * f (4 / 6) + 3600 * f (5 / 6) - 870 * f 1)
      + t ^ 6 * (600 * f 1) := by
  obtain ⟨p, h1, h2⟩ := h
  have e : ∀ x, f x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 + p.coeff 4 * x ^ 4
      + p.coeff 5 * x ^ 5 + p.coeff 6 * x ^ 6 := fun x => by
    rw [h2, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le h1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  simp only [e]; ring

/-! ## Integer tests -/

def allP (r : R4) : Bool := ps r.a && ps r.b && ps r.c && ps r.d

/-- A cubic with Bernstein controls `r` is positive on `[0,1]`, by halving. -/
def posi : Nat → R4 → Bool
  | 0, r => allP r
  | f + 1, r => allP r || (ps r.a && ps r.d &&
      (let u := r.a + r.b; let v := r.b + r.c; let w := r.c + r.d; let p := u + v; let q := v + w; let m := p + q
       posi f ⟨8 * r.a, 4 * u, 2 * p, m⟩ && posi f ⟨m, 2 * q, 4 * w, 8 * r.d⟩))

/-- Samples at `0, 1/3, 2/3, 1` to controls, times 18. -/
def ct (r : R4) : R4 :=
  ⟨18 * r.a, 54 * r.b + 6 * r.d - (15 * r.a + 27 * r.c), 6 * r.a + 54 * r.c - (27 * r.b + 15 * r.d), 18 * r.d⟩

def cm1 (a b c d e f g : Int) : Int := 3600 * b + 4000 * d + 720 * f - (870 * a + 4500 * c + 2250 * e + 100 * g)
def cm2 (a b c d e f g : Int) : Int := 908 * a + 12060 * c + 7380 * e + 348 * g - (5328 * b + 12320 * d + 2448 * f)
def cm3 (a b c d e f g : Int) : Int := 4536 * (b + f) + 18000 * d - (681 * (a + g) + 12555 * (c + e))
def mapR (w : Int → Int → Int → Int → Int → Int → Int → Int) (a b c d e f g : R4) : R4 :=
  ⟨w a.a b.a c.a d.a e.a f.a g.a, w a.b b.b c.b d.b e.b f.b g.b, w a.c b.c c.c d.c e.c f.c g.c,
    w a.d b.d c.d d.d e.d f.d g.d⟩

def pos63 (a b c d e f g : R4) : Bool :=
  posi 6 (ct a) && posi 6 (ct g) && posi 6 (ct (mapR cm1 a b c d e f g)) && posi 6 (ct (mapR cm2 a b c d e f g)) &&
  posi 6 (ct (mapR cm3 a b c d e f g)) && posi 6 (ct (mapR cm2 g f e d c b a)) && posi 6 (ct (mapR cm1 g f e d c b a))

structure R3 where
  a : Int
  b : Int
  c : Int

/-- A quadratic with values `a, b, c` at `0, 1/2, 1` is positive on `[0,1]`. -/
def quadP (r : R3) : Bool :=
  let m := 4 * r.b - (r.a + r.c)
  ps r.a && ps r.c && (nn m || ps (4 * (r.a * r.c) - m * m))
def map3 (w : Int → Int → Int → Int → Int) (a b c d : R3) : R3 :=
  ⟨w a.a b.a c.a d.a, w a.b b.b c.b d.b, w a.c b.c c.c d.c⟩
def dm (a b c d : Int) : Int := 54 * b + 6 * d - (15 * a + 27 * c)
def pos32 (a b c d : R3) : Bool := quadP a && quadP d && quadP (map3 dm a b c d) && quadP (map3 dm d c b a)

/-! ## Soundness -/

noncomputable def bn (r : R4) (t : ℝ) : ℝ :=
  (1 - t) ^ 3 * r.a + 3 * t * (1 - t) ^ 2 * r.b + 3 * t ^ 2 * (1 - t) * r.c + t ^ 3 * r.d

theorem allP_sound {r : R4} (h : allP r = true) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < bn r t := by
  simp only [allP, Bool.and_eq_true, ps_iff] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  have a : (0 : ℝ) < r.a := by exact_mod_cast a
  have b : (0 : ℝ) < r.b := by exact_mod_cast b
  have c : (0 : ℝ) < r.c := by exact_mod_cast c
  have d : (0 : ℝ) < r.d := by exact_mod_cast d
  have ht : 0 ≤ 1 - t := by linarith
  unfold bn
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · have : 0 < t ^ 3 * r.d := by positivity
    have : 0 ≤ (1 - t) ^ 3 * r.a := by positivity
    have : 0 ≤ 3 * t * (1 - t) ^ 2 * r.b := by positivity
    have : 0 ≤ 3 * t ^ 2 * (1 - t) * r.c := by positivity
    linarith

theorem posi_sound (n : ℕ) : ∀ {r : R4}, posi n r = true → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 < bn r t := by
  induction n with
  | zero => intro r h t h0 h1; exact allP_sound h h0 h1
  | succ n ih =>
    intro r h t h0 h1
    simp only [posi, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨-, hl, hr⟩
    · exact allP_sound h h0 h1
    · rcases le_total t (1 / 2) with g | g
      · have := ih hl (t := 2 * t) (by linarith) (by linarith)
        refine pos_of_mul_pos_right (a := (8 : ℝ)) (lt_of_lt_of_eq this ?_) (by norm_num)
        unfold bn; push_cast; ring
      · have := ih hr (t := 2 * t - 1) (by linarith) (by linarith)
        refine pos_of_mul_pos_right (a := (8 : ℝ)) (lt_of_lt_of_eq this ?_) (by norm_num)
        unfold bn; push_cast; ring

/-- The row `r` samples `c · f`. -/
structure Row (r : R4) (κ : ℝ) (f : ℝ → ℝ) : Prop where
  a : (r.a : ℝ) = κ * f 0
  b : (r.b : ℝ) = κ * f (1 / 3)
  c : (r.c : ℝ) = κ * f (2 / 3)
  d : (r.d : ℝ) = κ * f 1

theorem ct_sound {r : R4} {c : ℝ} {f : ℝ → ℝ} (hf : Dg 3 f) (R : Row r c f) (t : ℝ) :
    bn (ct r) t = 18 * c * f t := by
  have h := interp3 hf t
  unfold bn ct
  push_cast
  rw [R.a, R.b, R.c, R.d]
  linear_combination (-c) * h

theorem pos63_sound {a b c d e f g : R4} (h : pos63 a b c d e f g = true) {k : ℝ} (hk : 0 < k) {F : ℝ → ℝ → ℝ}
    (h3 : ∀ s, Dg 3 (F s)) (h6 : ∀ t, Dg 6 (fun s => F s t))
    (r0 : Row a k (F 0)) (r1 : Row b k (F (1 / 6))) (r2 : Row c k (F (2 / 6))) (r3 : Row d k (F (3 / 6)))
    (r4 : Row e k (F (4 / 6))) (r5 : Row f k (F (5 / 6))) (r6 : Row g k (F 1))
    {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 < F s t := by
  simp only [pos63, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨p0, p6⟩, p1⟩, p2⟩, p3⟩, p4⟩, p5⟩ := h
  have e0 := ct_sound (h3 _) r0 t; have e1 := ct_sound (h3 _) r1 t; have e2 := ct_sound (h3 _) r2 t
  have e3 := ct_sound (h3 _) r3 t; have e4 := ct_sound (h3 _) r4 t; have e5 := ct_sound (h3 _) r5 t
  have e6 := ct_sound (h3 _) r6 t
  have q0 := posi_sound 6 p0 t0 t1; have q1 := posi_sound 6 p1 t0 t1; have q2 := posi_sound 6 p2 t0 t1
  have q3 := posi_sound 6 p3 t0 t1; have q4 := posi_sound 6 p4 t0 t1; have q5 := posi_sound 6 p5 t0 t1
  have q6 := posi_sound 6 p6 t0 t1
  have g1 : bn (ct (mapR cm1 a b c d e f g)) t = -870 * bn (ct a) t + 3600 * bn (ct b) t - 4500 * bn (ct c) t
      + 4000 * bn (ct d) t - 2250 * bn (ct e) t + 720 * bn (ct f) t - 100 * bn (ct g) t := by
    simp only [bn, ct, mapR, cm1]; push_cast; ring
  have g2 : bn (ct (mapR cm2 a b c d e f g)) t = 908 * bn (ct a) t - 5328 * bn (ct b) t + 12060 * bn (ct c) t
      - 12320 * bn (ct d) t + 7380 * bn (ct e) t - 2448 * bn (ct f) t + 348 * bn (ct g) t := by
    simp only [bn, ct, mapR, cm2]; push_cast; ring
  have g3 : bn (ct (mapR cm3 a b c d e f g)) t = -681 * bn (ct a) t + 4536 * bn (ct b) t - 12555 * bn (ct c) t
      + 18000 * bn (ct d) t - 12555 * bn (ct e) t + 4536 * bn (ct f) t - 681 * bn (ct g) t := by
    simp only [bn, ct, mapR, cm3]; push_cast; ring
  have g4 : bn (ct (mapR cm2 g f e d c b a)) t = 348 * bn (ct a) t - 2448 * bn (ct b) t + 7380 * bn (ct c) t
      - 12320 * bn (ct d) t + 12060 * bn (ct e) t - 5328 * bn (ct f) t + 908 * bn (ct g) t := by
    simp only [bn, ct, mapR, cm2]; push_cast; ring
  have g5 : bn (ct (mapR cm1 g f e d c b a)) t = -100 * bn (ct a) t + 720 * bn (ct b) t - 2250 * bn (ct c) t
      + 4000 * bn (ct d) t - 4500 * bn (ct e) t + 3600 * bn (ct f) t - 870 * bn (ct g) t := by
    simp only [bn, ct, mapR, cm1]; push_cast; ring
  rw [g1, e0, e1, e2, e3, e4, e5, e6] at q1; rw [g2, e0, e1, e2, e3, e4, e5, e6] at q2
  rw [g3, e0, e1, e2, e3, e4, e5, e6] at q3; rw [g4, e0, e1, e2, e3, e4, e5, e6] at q4
  rw [g5, e0, e1, e2, e3, e4, e5, e6] at q5; rw [e0] at q0; rw [e6] at q6
  have hi := interp6 (h6 t) s
  have hs : 0 ≤ 1 - s := by linarith
  have w1 := mul_nonneg (by positivity : 0 ≤ 6 * s * (1 - s) ^ 5) q1.le
  have w2 := mul_nonneg (by positivity : 0 ≤ 15 * s ^ 2 * (1 - s) ^ 4) q2.le
  have w3 := mul_nonneg (by positivity : 0 ≤ 20 * s ^ 3 * (1 - s) ^ 3) q3.le
  have w4 := mul_nonneg (by positivity : 0 ≤ 15 * s ^ 4 * (1 - s) ^ 2) q4.le
  have w5 := mul_nonneg (by positivity : 0 ≤ 6 * s ^ 5 * (1 - s)) q5.le
  have w0 : 0 < (1 - s) ^ 6 * (18 * k * F 0 t) + s ^ 6 * (18 * k * F 1 t) := by
    rcases s0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_pos (by positivity : 0 < s ^ 6) q6
      have := mul_nonneg (by positivity : 0 ≤ (1 - s) ^ 6) q0.le
      linarith
  refine pos_of_mul_pos_right (a := 18 * k * 600) ?_ (by positivity)
  have : 18 * k * 600 * F s t = 18 * k * (600 * F s t) := by ring
  rw [this, hi]
  linarith

/-- The row `r` samples `c · f`. -/
structure Row3 (r : R3) (κ : ℝ) (f : ℝ → ℝ) : Prop where
  a : (r.a : ℝ) = κ * f 0
  b : (r.b : ℝ) = κ * f (1 / 2)
  c : (r.c : ℝ) = κ * f 1

theorem quadP_sound {r : R3} (h : quadP r = true) {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} (hf : Dg 2 f) (R : Row3 r c f)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 < f t := by
  simp only [quadP, Bool.and_eq_true, Bool.or_eq_true, ps_iff, nn_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 : (0 : ℝ) < r.a := by exact_mod_cast h1
  have h2 : (0 : ℝ) < r.c := by exact_mod_cast h2
  refine pos_of_mul_pos_right (a := c) ?_ hc.le
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * r.b - (r.a + r.c) := ⟨_, rfl⟩
  have e : c * f t = (1 - t) ^ 2 * r.a + t * (1 - t) * m + t ^ 2 * r.c := by
    rw [interp2 hf t, hm, R.a, R.b, R.c]; ring
  rw [e]
  have ht : 0 ≤ 1 - t := by linarith
  rcases h3 with h3 | h3
  · have h3 : (0 : ℝ) ≤ m := by rw [hm]; exact_mod_cast h3
    have := mul_nonneg (mul_nonneg t0 ht) h3
    rcases t0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_pos (by positivity : 0 < t ^ 2) h2
      have := mul_nonneg (sq_nonneg (1 - t)) h1.le
      linarith
  · have h3 : 0 < 4 * (r.a * r.c) - m * m := by rw [hm]; exact_mod_cast h3
    refine pos_of_mul_pos_right (a := 4 * (r.a : ℝ)) ?_ (by linarith)
    rcases t0.eq_or_lt with h | h
    · rw [← h]; linarith [mul_pos h1 h1]
    · have := mul_pos (by positivity : 0 < t ^ 2) h3
      linarith [sq_nonneg (2 * (1 - t) * r.a + t * m)]

theorem pos32_sound {a b c d : R3} (h : pos32 a b c d = true) {k : ℝ} (hk : 0 < k) {F : ℝ → ℝ → ℝ}
    (h2 : ∀ s, Dg 2 (F s)) (h3 : ∀ t, Dg 3 (fun s => F s t))
    (r0 : Row3 a k (F 0)) (r1 : Row3 b k (F (1 / 3))) (r2 : Row3 c k (F (2 / 3))) (r3 : Row3 d k (F 1))
    {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 < F s t := by
  simp only [pos32, Bool.and_eq_true] at h
  obtain ⟨⟨⟨p0, p3⟩, p1⟩, p2⟩ := h
  have q0 := quadP_sound p0 hk (h2 _) r0 t0 t1
  have q3 := quadP_sound p3 hk (h2 _) r3 t0 t1
  have q1 := quadP_sound (f := fun t => -15 * F 0 t + 54 * F (1 / 3) t - 27 * F (2 / 3) t + 6 * F 1 t) p1 hk
    ((((((Dg.con (-15) 0).mul (h2 _)).add ((Dg.con 54 0).mul (h2 _))).sub ((Dg.con 27 0).mul (h2 _))).add
      ((Dg.con 6 0).mul (h2 _))).mono (by norm_num))
    ⟨by simp only [map3, dm]; push_cast; rw [r0.a, r1.a, r2.a, r3.a]; ring,
      by simp only [map3, dm]; push_cast; rw [r0.b, r1.b, r2.b, r3.b]; ring,
      by simp only [map3, dm]; push_cast; rw [r0.c, r1.c, r2.c, r3.c]; ring⟩ t0 t1
  have q2 := quadP_sound (f := fun t => 6 * F 0 t - 27 * F (1 / 3) t + 54 * F (2 / 3) t - 15 * F 1 t) p2 hk
    ((((((Dg.con 6 0).mul (h2 _)).sub ((Dg.con 27 0).mul (h2 _))).add ((Dg.con 54 0).mul (h2 _))).sub
      ((Dg.con 15 0).mul (h2 _))).mono (by norm_num))
    ⟨by simp only [map3, dm]; push_cast; rw [r0.a, r1.a, r2.a, r3.a]; ring,
      by simp only [map3, dm]; push_cast; rw [r0.b, r1.b, r2.b, r3.b]; ring,
      by simp only [map3, dm]; push_cast; rw [r0.c, r1.c, r2.c, r3.c]; ring⟩ t0 t1
  have hi := interp3 (h3 t) s
  have hs : 0 ≤ 1 - s := by linarith
  have w1 := mul_nonneg (by positivity : 0 ≤ 3 * s * (1 - s) ^ 2) q1.le
  have w2 := mul_nonneg (by positivity : 0 ≤ 3 * s ^ 2 * (1 - s)) q2.le
  have w0 : 0 < (1 - s) ^ 3 * F 0 t + s ^ 3 * F 1 t := by
    rcases s0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_pos (by positivity : 0 < s ^ 3) q3
      have := mul_nonneg (by positivity : 0 ≤ (1 - s) ^ 3) q0.le
      linarith
  linarith

end DHK4.Cover.Cov
