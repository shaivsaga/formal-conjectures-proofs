module

public import DHK4.Cover.CovSignP
public import DHK4.Cover.CovLeaf
public import DHK4.Cover.Shorten
public import DHK4.Cover.SavingCoeff

/-! # Sign leaves: savings and the shortened root -/

@[expose] public section

namespace DHK4.Cover.Cov
open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts DHK4.Shoulder DHK4.Profile.Ck
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k) (v : Fin k)

/-- `y` is a proved reduction of the root cost at `v`. -/
def Red (r y : ℝ) : Prop := 0 ≤ y ∧ y ≤ r - degH W v ∧
  highT W v ≤ eps W / 2 - FVal * (1 - r) ^ 2 + GVal W * (r - degH W v) / degL W v - (eps W + GVal W / degL W v) * y

variable {W v}

theorem red_zero (hF : W.FailsStrict (cExt : ℝ)) (hv : ¬ W.deg v < 1 / 2) {E r : ℝ} (hE : eps W ≤ E) (hr : 0 < r)
    (hr2 : r < 1 / 2) (hx : degH W v ≤ r) (hgap : (E / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2) : Red W v r 0 := by
  have h0 := mul_le_mul_of_nonneg_right (by linarith : eps W / 2 - FVal ≤ E / 2 - FVal) (by linarith : 0 ≤ 1 - 2 * r)
  have h := (highT_r_le W hF v r hv hr hr2 (lt_of_le_of_lt h0 hgap) hx).2
  refine ⟨le_rfl, by linarith, h.trans (le_of_eq ?_)⟩
  ring

theorem red_short (hF : W.FailsStrict (cExt : ℝ)) {B : Bounds} (hI : InBounds W B) (hv : ¬ W.deg v < 1 / 2) {r sl P a b : ℝ}
    (hr : 0 < r) (hr2 : r < 1 / 2) (hx : degH W v ≤ r) (hgap : (B.E / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2)
    (hsl : 0 < sl) (hD : B.E - 2 * FVal * (1 - r) ≤ sl) (ha : 0 < a) (hb : 0 < b) (hP : 0 ≤ P)
    (hsav : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → f ^ 2 * P ≤ (degH W v + f * degL W v) ^ 2 / 4 -
        ee W.G (fun u => if W.G.Adj v u then (if W.deg u < 1 / 2 then f * W.w u else W.w u) else 0)) :
    Red W v r (4 * a * b * (P * (r - degH W v) ^ 2) /
      ((a + b) ^ 2 * sl * degL W v ^ 2 + 4 * a * (a + b) * (P * (r - degH W v)))) := by
  have h := shorten W B r sl (a / b) P v hF hI hv hr hr2 hx hgap hsl hD (div_pos ha hb) hP hsav
  have hdeg := degH_add_degL W v
  have hBp : 0 < degL W v := by linarith [not_lt.mp hv]
  set f := r - degH W v with hf
  have hf0 : 0 ≤ f := by rw [hf]; linarith
  have hPf : 0 ≤ P * f := mul_nonneg hP hf0
  have hden : 0 < (a + b) ^ 2 * sl * degL W v ^ 2 + 4 * a * (a + b) * (P * f) := by positivity
  have hy : (if f = 0 then 0 else P * f ^ 2 / (((1 + a / b) ^ 2 / (4 * (a / b))) * sl * degL W v ^ 2 + (1 + a / b) * P * f))
      = 4 * a * b * (P * f ^ 2) / ((a + b) ^ 2 * sl * degL W v ^ 2 + 4 * a * (a + b) * (P * f)) := by
    split_ifs with h0
    · rw [h0]; ring
    · have e : (a + b) ^ 2 * sl * degL W v ^ 2 + 4 * a * (a + b) * (P * f)
          = 4 * a * b * (((1 + a / b) ^ 2 / (4 * (a / b))) * sl * degL W v ^ 2 + (1 + a / b) * P * f) := by
        field_simp; ring
      rw [e, mul_div_mul_left _ _ (by positivity : 4 * a * b ≠ 0)]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hden]
    have h1 : 0 ≤ f * ((a + b) ^ 2 * sl * degL W v ^ 2) := by positivity
    have h2 : 0 ≤ 4 * a * a * (P * f * f) := by positivity
    linarith
  · rw [← hy]
    exact h

/-! ## Savings at a point, and between two points -/

def Fst (A W s n p : ℝ) : Prop := p ≤ (s - n) * (1 / 2 - s) - A * W ∧ p ≤ (s - n) * (1 / 2 - s) - (s - n) * W
def Snd (A W s n p : ℝ) : Prop := ∃ u q, W * (A + n) ≤ u ∧ s * (1 / 2 - s - A) ≤ u ∧ 0 ≤ q ∧
  q ^ 2 ≤ u * (s * (1 / 2 - s - A)) ∧ p ≤ (s - n) * (1 / 2 - s - W) - (u + s * (1 / 2 - s - A) - 2 * q)
def En (R W n p : ℝ) : Prop := p ≤ R * (1 / 2 - n - R - W)
def Fl (A W b n p : ℝ) : Prop := 2 * A ≤ 1 / 2 - n ∧ 2 * W ≤ 1 / 2 - n ∧ 2 * W ≤ b ∧
  p * (4 * (b + 2 * W) ^ 2) ≤ b ^ 2 * (b - 2 * W) * (b + 2 * W)
    + (1 / 2 - n - b) * ((2 * b - 4 * W) * (b + 2 * W) ^ 2 + 16 * W ^ 3)

theorem mix {x y x' y' t : ℝ} (h : x ≤ y) (g : x' ≤ y') (t0 : 0 ≤ t) (t1 : t ≤ 1) : x + (x' - x) * t ≤ y + (y' - y) * t := by
  linarith [mul_nonneg t0 (sub_nonneg.mpr g), mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr h)]

section it
variable {A X s R b n n' p p' t : ℝ}
theorem Fst.it (h : Fst A X s n p) (g : Fst A X s n' p') (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Fst A X s (n + (n' - n) * t) (p + (p' - p) * t) :=
  ⟨(mix h.1 g.1 t0 t1).trans (le_of_eq (by ring)), (mix h.2 g.2 t0 t1).trans (le_of_eq (by ring))⟩
theorem En.it (h : En R X n p) (g : En R X n' p') (t0 : 0 ≤ t) (t1 : t ≤ 1) : En R X (n + (n' - n) * t) (p + (p' - p) * t) :=
  (mix h g t0 t1).trans (le_of_eq (by ring))
theorem Fl.it (h : Fl A X b n p) (g : Fl A X b n' p') (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Fl A X b (n + (n' - n) * t) (p + (p' - p) * t) := by
  have h1 := mix h.1 g.1 t0 t1; have h2 := mix h.2.1 g.2.1 t0 t1; have h3 := mix h.2.2.2 g.2.2.2 t0 t1
  exact ⟨by linarith, by linarith, h.2.2.1, by linarith⟩
theorem Snd.it (h : Snd A X s n p) (g : Snd A X s n' p') (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Snd A X s (n + (n' - n) * t) (p + (p' - p) * t) := by
  obtain ⟨u, q, h1, h2, h3, h4, h5⟩ := h; obtain ⟨u', q', g1, g2, g3, g4, g5⟩ := g
  have i1 := mix h1 g1 t0 t1; have i2 := mix h2 g2 t0 t1; have i3 := mix h3 g3 t0 t1; have i4 := mix h4 g4 t0 t1
  have i5 := mix h5 g5 t0 t1
  refine ⟨u + (u' - u) * t, q + (q' - q) * t, by linarith, by linarith, by linarith, ?_, by linarith⟩
  linarith [mul_nonneg (mul_nonneg t0 (sub_nonneg.mpr t1)) (sq_nonneg (q - q'))]
end it

/-- The second saving in the form used by `saving_coeff`. -/
theorem Snd.le {A X s n p : ℝ} (h : Snd A X s n p) (h1 : 0 ≤ s * (1 / 2 - s - A)) :
    p ≤ (s - n) * (1 / 2 - s - X) - (max 0 (Real.sqrt ((A + n) * X) - Real.sqrt (s * (1 / 2 - s - A)))) ^ 2 := by
  obtain ⟨u, q, a1, a2, a3, a4, a5⟩ := h
  have hu : 0 ≤ u := h1.trans a2
  set V := s * (1 / 2 - s - A)
  have b1 : Real.sqrt ((A + n) * X) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
  have b2 : Real.sqrt V ≤ Real.sqrt u := Real.sqrt_le_sqrt a2
  have b3 : max 0 (Real.sqrt ((A + n) * X) - Real.sqrt V) ≤ Real.sqrt u - Real.sqrt V :=
    max_le (sub_nonneg.mpr b2) (by linarith)
  have b4 := pow_le_pow_left₀ (le_max_left _ _) b3 2
  have b5 : q ≤ Real.sqrt u * Real.sqrt V := by
    rw [← Real.sqrt_mul hu]; exact Real.le_sqrt_of_sq_le a4
  have b6 := Real.sq_sqrt hu
  have b7 := Real.sq_sqrt h1
  linarith

theorem Fl.le {A X b n p : ℝ} (h : Fl A X b n p) (hX : 0 < X) :
    p ≤ (1 / 2 - n) ^ 2 * (1 / 2 - n - 2 * X) / (4 * (1 / 2 - n + 2 * X)) := by
  obtain ⟨-, a2, a3, a4⟩ := h
  set B := 1 / 2 - n
  have hq : 0 < b + 2 * X := by linarith
  have hB : 0 < B + 2 * X := by linarith
  rw [le_div_iff₀ (by linarith)]
  have h1 : 16 * X ^ 3 ≤ (B + 2 * X) * (b + 2 * X) ^ 2 := by
    have g1 : (4 * X) ^ 2 ≤ (b + 2 * X) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have g2 := mul_le_mul (by linarith : 4 * X ≤ B + 2 * X) g1 (by positivity) hB.le
    have g3 : 0 ≤ X ^ 3 := by positivity
    linarith
  have h2 := mul_nonneg (sq_nonneg (B - b)) (sub_nonneg.mpr h1)
  have h3 := mul_le_mul_of_nonneg_right a4 hB.le
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (b + 2 * X) ^ 2)
  linarith

/-- Any of the savings feeds the shortening. -/
theorem save_sound (hF : W.FailsStrict (cExt : ℝ)) {B : Bounds} (hI : InBounds W B) (hv : ¬ W.deg v < 1 / 2)
    {R P b n : ℝ} (hn : n = degH W v - (W.deg v - 1 / 2)) (s2 : 2 * B.s ≤ 1 - B.h1) (hW : 0 < B.W_hi)
    (hU : B.U ≤ R * B.W_hi) (hs : n ≤ B.s)
    (h : P ≤ (B.s - n) * (1 / 2 - B.s) - B.U ∨
      ((Fst (B.h1 - 1 / 2) B.W_hi B.s n P ∨ ((0 < B.s ∧ (aVal W + B.s) * WCoord W ≤ W.uMass ∧ B.h1 - 1 / 2 ≤ 1 / 2 - B.s) ∧
        Snd (B.h1 - 1 / 2) B.W_hi B.s n P)) ∧ (En R B.W_hi n P ∨ Fl (B.h1 - 1 / 2) B.W_hi b n P))) :
    ∀ f : ℝ, 0 ≤ f → f ≤ 1 → f ^ 2 * P ≤ (degH W v + f * degL W v) ^ 2 / 4 -
        ee W.G (fun u => if W.G.Adj v u then (if W.deg u < 1 / 2 then f * W.w u else W.w u) else 0) := by
  intro f f0 f1
  have hdeg := degH_add_degL W v
  have hBn : degL W v = 1 / 2 - n := by rw [hn]; linarith
  have key := fun N K => saving_coeff W B v R N K P f hF hI hv s2 hW hU
  dsimp only at key
  rw [← hn] at key
  rcases h with h | ⟨h, g⟩
  · exact key _ _ (by linarith) (Or.inl rfl) (Or.inl rfl) (Or.inl (by linarith)) f0 f1
  have hK : ∃ K, P ≤ K ∧ (K = R * (degL W v - R - B.W_hi) ∨
      (2 * max (B.h1 - 1 / 2) B.W_hi ≤ degL W v ∧
        K = degL W v ^ 2 * (degL W v - 2 * B.W_hi) / (4 * (degL W v + 2 * B.W_hi)))) := by
    rcases g with g | g
    · exact ⟨_, le_of_le_of_eq g (by rw [hBn]), Or.inl rfl⟩
    · refine ⟨_, le_of_le_of_eq (g.le hW) (by rw [hBn]), Or.inr ⟨?_, rfl⟩⟩
      rw [hBn]
      rcases max_choice (B.h1 - 1 / 2) B.W_hi with e | e <;> rw [e]
      · exact g.1
      · exact g.2.1
  obtain ⟨K, hPK, hK⟩ := hK
  rcases h with h | ⟨⟨h1, h2, h3⟩, h⟩
  · refine key _ K (by linarith) (Or.inl rfl) hK (Or.inr ⟨?_, hPK⟩) f0 f1
    rcases max_choice (B.h1 - 1 / 2) (B.s - n) with e | e <;> rw [e]
    · exact h.1
    · exact h.2
  · exact key _ K (by linarith) (Or.inr ⟨h1, h2, h3, rfl⟩) hK
      (Or.inr ⟨h.le (mul_nonneg h1.le (by linarith)), hPK⟩) f0 f1

/-! ## Integer test of a saving at one end of an interval -/

def fstI (A W s n p : Int) : Bool :=
  let e := (s - n) * (500000 - s) - p
  nn (e - A * W) && nn (e - (s - n) * W)
def sndI (A W s n p q : Int) : Bool :=
  let V := s * (500000 - s - A)
  let U := W * (A + n)
  let u := bif nn (U - V) then U else V
  nn q && nn (u * V - q * q) && nn ((s - n) * (500000 - s - W) - (u + V - 2 * q) - p)
def enI (R W n p : Int) : Bool := nn (R * (500000 - n - R - W) - p)
def flI (A W b n p : Int) : Bool :=
  let q := b + 2 * W
  let B := 500000 - n
  nn (B - 2 * A) && nn (B - 2 * W) && nn (b - 2 * W) &&
  nn (b * b * (b - 2 * W) * q + (B - b) * ((2 * b - 4 * W) * (q * q) + 16 * (W * W * W)) - p * (4 * (q * q)))

/-- Kinds: 1 all low edges, 2 to 5 the four pairs. `st` allows the second saving. -/
def savI (A W s U R : Int) (st : Bool) (kd : Nat) (b n p q : Int) : Bool :=
  nn p && match kd with
  | 1 => nn ((s - n) * (500000 - s) - U - p)
  | 2 => fstI A W s n p && enI R W n p
  | 3 => st && (sndI A W s n p q && enI R W n p)
  | 4 => fstI A W s n p && flI A W b n p
  | _ => st && (sndI A W s n p q && flI A W b n p)

section int
variable {A X s R U b n n' p p' q q' : ℤ}
theorem fstI_sound (h : fstI A X s n p = true) : Fst (m1 A) (m1 X) (m1 s) (m1 n) (m2 p) := by
  simp only [fstI, Bool.and_eq_true, nn_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : (0 : ℝ) ≤ (s - n) * (500000 - s) - p - A * X := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ (s - n) * (500000 - s) - p - (s - n) * X := by exact_mod_cast h2
  rw [of1 s, of1 n, of2 p, of1 A, of1 X] at h1
  rw [of1 s, of1 n, of2 p, of1 X] at h2
  exact ⟨by linarith, by linarith⟩
theorem enI_sound (h : enI R X n p = true) : En (m1 R) (m1 X) (m1 n) (m2 p) := by
  simp only [enI, nn_iff] at h
  have h1 : (0 : ℝ) ≤ R * (500000 - n - R - X) - p := by exact_mod_cast h
  rw [of1 R, of1 n, of2 p, of1 X] at h1
  unfold En; linarith
theorem flI_sound (h : flI A X b n p = true) : Fl (m1 A) (m1 X) (m1 b) (m1 n) (m2 p) := by
  simp only [flI, Bool.and_eq_true, nn_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 : (0 : ℝ) ≤ 500000 - n - 2 * A := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ 500000 - n - 2 * X := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ b - 2 * X := by exact_mod_cast h3
  have h4 : (0 : ℝ) ≤ b * b * (b - 2 * X) * (b + 2 * X) + (500000 - n - b) * ((2 * b - 4 * X) * ((b + 2 * X) * (b + 2 * X))
    + 16 * (X * X * X)) - p * (4 * ((b + 2 * X) * (b + 2 * X))) := by exact_mod_cast h4
  rw [of1 n, of1 A] at h1; rw [of1 n, of1 X] at h2; rw [of1 b, of1 X] at h3
  rw [of1 b, of1 X, of1 n, of2 p] at h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem sndI_sound (h : sndI A X s n p q = true) : Snd (m1 A) (m1 X) (m1 s) (m1 n) (m2 p) := by
  simp only [sndI, Bool.and_eq_true, nn_iff] at h
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = (bif nn (X * (A + n) - s * (500000 - s - A)) then X * (A + n) else s * (500000 - s - A)) :=
    ⟨_, rfl⟩
  rw [← hu] at h
  have g : X * (A + n) ≤ u ∧ s * (500000 - s - A) ≤ u := by
    cases hc : nn (X * (A + n) - s * (500000 - s - A)) with
    | true =>
      rw [hc, Bool.cond_true] at hu
      have := nn_iff.mp hc
      exact ⟨hu.ge, by linarith⟩
    | false =>
      rw [hc, Bool.cond_false] at hu
      have : ¬ 0 ≤ X * (A + n) - s * (500000 - s - A) := fun h => by rw [nn_iff.mpr h] at hc; exact Bool.noConfusion hc
      exact ⟨by linarith [not_le.mp this], hu.ge⟩
  obtain ⟨g1, g2⟩ := g
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have g1 : (X : ℝ) * (A + n) ≤ u := by exact_mod_cast g1
  have g2 : (s : ℝ) * (500000 - s - A) ≤ u := by exact_mod_cast g2
  have h1 : (0 : ℝ) ≤ q := by exact_mod_cast h1
  have h2 : (0 : ℝ) ≤ u * (s * (500000 - s - A)) - q * q := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ (s - n) * (500000 - s - X) - (u + s * (500000 - s - A) - 2 * q) - p := by exact_mod_cast h3
  rw [of1 X, of1 A, of1 n, of2 u] at g1
  rw [of1 s, of1 A, of2 u] at g2
  rw [of2 q] at h1
  rw [of2 u, of1 s, of1 A, of2 q] at h2
  rw [of1 s, of1 n, of1 X, of2 u, of1 A, of2 q, of2 p] at h3
  exact ⟨m2 u, m2 q, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem savI_sound {st : Bool} {kd : ℕ} {T : Prop} (hT : st = true → T) (h : savI A X s U R st kd b n p q = true)
    (g : savI A X s U R st kd b n' p' q' = true) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {N P : ℝ}
    (hN : N = m1 n + (m1 n' - m1 n) * t) (hP : P = m2 p + (m2 p' - m2 p) * t) :
    0 ≤ P ∧ (P ≤ (m1 s - N) * (1 / 2 - m1 s) - m2 U ∨ ((Fst (m1 A) (m1 X) (m1 s) N P ∨ (T ∧ Snd (m1 A) (m1 X) (m1 s) N P)) ∧
      (En (m1 R) (m1 X) N P ∨ Fl (m1 A) (m1 X) (m1 b) N P))) := by
  subst hN hP
  simp only [savI, Bool.and_eq_true, nn_iff] at h g
  obtain ⟨h0, h⟩ := h; obtain ⟨g0, g⟩ := g
  have h0 : (0 : ℝ) ≤ p := by exact_mod_cast h0
  have g0 : (0 : ℝ) ≤ p' := by exact_mod_cast g0
  rw [of2 p] at h0; rw [of2 p'] at g0
  refine ⟨by linarith [mix (by linarith : 0 ≤ m2 p) (by linarith : 0 ≤ m2 p') t0 t1], ?_⟩
  split at h
  · left
    simp only [nn_iff] at h g
    have h : (0 : ℝ) ≤ (s - n) * (500000 - s) - U - p := by exact_mod_cast h
    have g : (0 : ℝ) ≤ (s - n') * (500000 - s) - U - p' := by exact_mod_cast g
    rw [of1 s, of1 n, of2 U, of2 p] at h; rw [of1 s, of1 n', of2 U, of2 p'] at g
    have := mix (by linarith : m2 p ≤ (m1 s - m1 n) * (1 / 2 - m1 s) - m2 U)
      (by linarith : m2 p' ≤ (m1 s - m1 n') * (1 / 2 - m1 s) - m2 U) t0 t1
    linarith
  · simp only [Bool.and_eq_true] at h g
    exact Or.inr ⟨Or.inl ((fstI_sound h.1).it (fstI_sound g.1) t0 t1), Or.inl ((enI_sound h.2).it (enI_sound g.2) t0 t1)⟩
  · simp only [Bool.and_eq_true] at h g
    exact Or.inr ⟨Or.inr ⟨hT h.1, (sndI_sound h.2.1).it (sndI_sound g.2.1) t0 t1⟩,
      Or.inl ((enI_sound h.2.2).it (enI_sound g.2.2) t0 t1)⟩
  · simp only [Bool.and_eq_true] at h g
    exact Or.inr ⟨Or.inl ((fstI_sound h.1).it (fstI_sound g.1) t0 t1), Or.inr ((flI_sound h.2).it (flI_sound g.2) t0 t1)⟩
  · split at g <;> try contradiction
    simp only [Bool.and_eq_true] at h g
    exact Or.inr ⟨Or.inr ⟨hT h.1, (sndI_sound h.2.1).it (sndI_sound g.2.1) t0 t1⟩,
      Or.inr ((flI_sound h.2.2).it (flI_sound g.2.2) t0 t1)⟩
end int

end DHK4.Cover.Cov
