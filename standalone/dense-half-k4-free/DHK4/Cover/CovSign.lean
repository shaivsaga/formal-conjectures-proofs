module

public import DHK4.Cover.CovSave
public import DHK4.Cover.CovTree
public import DHK4.Cover.Dual

/-! # Sign leaves of the COVER checker -/

@[expose] public section

namespace DHK4.Cover.Cov
open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts DHK4.Shoulder DHK4.Profile.Ck
open scoped BigOperators

/-- One interval `[a, b]` of `n`: no saving, the plateau `n ≥ s`, or a saving of kind `kd` from `pa` to `pb`
with roots `qa, qb` and `η = d/e`. -/
inductive Pc where
  | fl (a b : Int)
  | pl (a b : Int)
  | sh (kd : Nat) (a b pa pb qa qb d e : Int)

def Pc.lo : Pc → Int
  | .fl a _ => a
  | .pl a _ => a
  | .sh _ a _ _ _ _ _ _ _ => a
def Pc.hi : Pc → Int
  | .fl _ b => b
  | .pl _ b => b
  | .sh _ _ b _ _ _ _ _ _ => b

/-- One corner in `(ε, Q)`: rounded `G`, `K`, `γ` in units `10⁻¹²`, and the intervals. -/
structure Corner where
  G : Int
  K : Int
  g : Int
  ps : List Pc

/-- A sign leaf. `cap` clamps the edge price at `A + s` (leaf `Vc`). `U` is in units `10⁻¹²`, the rest in `10⁻⁶`. -/
structure Sg where
  j : J
  f : F0
  s : Int
  cap : Bool
  al : Int
  be : Int
  pr : Int
  A : Int
  W : Int
  X : Int
  r : Int
  sl : Int
  U : Int
  R : Int
  e : Int
  E : Int
  c1 : Corner
  c2 : Corner
  c3 : Corner
  c4 : Corner

def mi2 (x : Int) : ℚ := (x : ℚ) / 1000000000000
theorem mil_cast (z : ℤ) : ((mil z : ℚ) : ℝ) = m1 z := by unfold mil m1; push_cast; ring
theorem mi2_cast (z : ℤ) : ((mi2 z : ℚ) : ℝ) = m2 z := by unfold mi2 m2; push_cast; ring

def pcOK (x : Sg) (st : Bool) (e : Int) (c : Corner) : Pc → Bool
  | .fl a b => (bif x.cap then nn (x.s - b) else true) && flT x.al x.be x.pr c.g x.X x.r c.G c.K 2 (x.A - x.s) a b
  | .pl a b => x.cap && nn (a - x.s) && flT x.al x.be x.pr c.g x.X x.r c.G c.K 0 (x.A + x.s) a b
  | .sh kd a b pa pb qa qb d v => nn (x.s - b) && ps d && ps v &&
      savI x.A x.W x.s x.U x.R st kd (500000 - (a + b) / 2) a pa qa &&
      savI x.A x.W x.s x.U x.R st kd (500000 - (a + b) / 2) b pb qb &&
      shT x.al x.be x.pr c.g x.X x.r x.sl c.G c.K e (x.A - x.s) a b pa pb d v

/-- The intervals run from `a` to `X` without gaps. -/
def chn (X : Int) : Int → List Pc → Bool
  | a, [] => nn (a - X)
  | a, p :: t => nn (a - p.lo) && ps (p.hi - p.lo) && chn X p.hi t

/-- One corner: `e` in units `10⁻⁶`, `ε, Q` its exact values. -/
def crnOK (c : Cell) (x : Sg) (st : Bool) (e : Int) (ε Q : ℚ) (d : Corner) : Bool :=
  decide (ε = mil e ∧ cExt - ε / 2 - Q ≤ mi2 d.G ∧ ε / 2 - FQ * (1 - mil x.r) ^ 2 ≤ mi2 d.K ∧
    mi2 d.g * (1 - c.l) ≤ 2 * mil x.al * (cExt + (c.l - 1 / 2) * (c.w' - 1 / 2)) + mil x.be * (cExt + ε / 2 - Q) ∧
    mi2 d.g * (1 - c.h) ≤ 2 * mil x.al * (cExt + (c.h - 1 / 2) * (c.w' - 1 / 2)) + mil x.be * (cExt + ε / 2 - Q) ∧
    0 ≤ ε * (1 / 2 - mil x.X) + (cExt - ε / 2 - Q)) &&
  zt x.al x.be d.g x.A x.X && chn x.X (-x.A) d.ps && d.ps.all (pcOK x st e d)

/-- The second saving needs `u ≥ (a + s) W`. -/
def Sg.st (c : Cell) (x : Sg) : Bool := decide (0 < x.s ∧ mil x.s * c.W ≤ c.v ∧ x.A ≤ 500000 - x.s)

def Sg.ok (c : Cell) (x : Sg) : Bool :=
  x.j.ok c && x.f.ok c (mil x.s) &&
  (nn x.al && nn x.be && nn x.pr && ps x.W && ps x.X && nn (x.r - x.X) && ps (500000 - x.r) && ps x.sl &&
    nn (x.R * x.W - x.U) && nn (x.A + x.s) && nn x.A) &&
  decide (mil x.A = c.h - 1 / 2 ∧ c.W ≤ mil x.W ∧ c.U ≤ mi2 x.U ∧ 1 - c.l - x.j.val ≤ mil x.X ∧
    2 * mil x.s ≤ 1 - c.h ∧ (c.E / 2 - FQ) * (1 - 2 * mil x.r) < FQ * mil x.r ^ 2 ∧
    c.E - 2 * FQ * (1 - mil x.r) ≤ mil x.sl) &&
  (crnOK c x (x.st c) x.e c.e c.v x.c1 && crnOK c x (x.st c) x.e c.e c.V x.c2 &&
    crnOK c x (x.st c) x.E c.E c.v x.c3 && crnOK c x (x.st c) x.E c.E c.V x.c4)

/-! ## Joining the four corners -/

/-- What a corner gives at one root. `z` is the price factor, `Bi = 1/B`, `ti = 1/t`, `w₀` the lower bound for `w`. -/
def CnOK (R : ℝ → Prop) (co z f Bi K0 al be w0 ti e q : ℝ) : Prop :=
  ∃ g G K, (cExt : ℝ) - e / 2 - q ≤ G ∧ e / 2 - K0 ≤ K ∧ g ≤ (2 * al * w0 + be * ((cExt : ℝ) + e / 2 - q)) * ti ∧
    0 ≤ e + ((cExt : ℝ) - e / 2 - q) * Bi ∧ 0 < co + g ∧
    ∃ y, R y ∧ 0 < co + g - z * (K + G * (f * Bi) - (e + G * Bi) * y)

theorem bilin {a b c e E v V ε Q : ℝ} (h1 : 0 < a + b * e + c * v) (h2 : 0 < a + b * e + c * V)
    (h3 : 0 < a + b * E + c * v) (h4 : 0 < a + b * E + c * V) (a1 : e ≤ ε) (a2 : ε ≤ E) (b1 : v ≤ Q) (b2 : Q ≤ V) :
    0 < a + b * ε + c * Q := by
  have g1 := aff (p := a + b * e) h1 h2 b1 b2
  have g2 := aff (p := a + b * E) h3 h4 b1 b2
  have := aff (p := a + c * Q) (q := b) (by linarith) (by linarith) a1 a2
  linarith

theorem join4 {R : ℝ → Prop} {co z f Bi K0 al be w0 ti e E v V ε Q γ T : ℝ} (hBi : 0 ≤ Bi) (hT : 0 ≤ T)
    (hR : ∀ y, R y → y ≤ f ∧ T ≤ ε / 2 - K0 + ((cExt : ℝ) - ε / 2 - Q) * (f * Bi) - (ε + ((cExt : ℝ) - ε / 2 - Q) * Bi) * y)
    (c1 : CnOK R co z f Bi K0 al be w0 ti e v) (c2 : CnOK R co z f Bi K0 al be w0 ti e V)
    (c3 : CnOK R co z f Bi K0 al be w0 ti E v) (c4 : CnOK R co z f Bi K0 al be w0 ti E V)
    (a1 : e ≤ ε) (a2 : ε ≤ E) (b1 : v ≤ Q) (b2 : Q ≤ V)
    (hγ : (2 * al * w0 + be * ((cExt : ℝ) + ε / 2 - Q)) * ti ≤ γ) : 0 < co + γ ∧ 0 < co + γ - z * T := by
  have one : ∀ {e q}, CnOK R co z f Bi K0 al be w0 ti e q →
      0 < co + (2 * al * w0 + be * ((cExt : ℝ) + e / 2 - q)) * ti ∧ ∃ y, R y ∧ ∀ y', R y' → y ≤ y' → 0 < z →
        0 < co + (2 * al * w0 + be * ((cExt : ℝ) + e / 2 - q)) * ti
          - z * (e / 2 - K0 + ((cExt : ℝ) - e / 2 - q) * (f * Bi) - (e + ((cExt : ℝ) - e / 2 - q) * Bi) * y') := by
    rintro e q ⟨g, G, K, h1, h2, h3, h4, h5, y, hy, h6⟩
    refine ⟨by linarith, y, hy, fun y' hy' hyy hz => ?_⟩
    have g1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (hR y hy).1)) hBi
    have g2 := mul_nonneg h4 (sub_nonneg.mpr hyy)
    have g3 := mul_nonneg hz.le (by linarith : 0 ≤ K + G * (f * Bi) - (e + G * Bi) * y
      - (e / 2 - K0 + ((cExt : ℝ) - e / 2 - q) * (f * Bi) - (e + ((cExt : ℝ) - e / 2 - q) * Bi) * y'))
    linarith
  obtain ⟨p1, y1, r1, q1⟩ := one c1; obtain ⟨p2, y2, r2, q2⟩ := one c2
  obtain ⟨p3, y3, r3, q3⟩ := one c3; obtain ⟨p4, y4, r4, q4⟩ := one c4
  have h0 : 0 < co + (2 * al * w0 + be * ((cExt : ℝ) + ε / 2 - Q)) * ti := by
    have := bilin (a := co + (2 * al * w0 + be * (cExt : ℝ)) * ti) (b := be * ti / 2) (c := -(be * ti))
      (by linarith) (by linarith) (by linarith) (by linarith) a1 a2 b1 b2
    linarith
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt z 0 with hz | hz
  · linarith [mul_nonneg (neg_nonneg.mpr hz) hT]
  · have mx : ∀ {a b}, R a → R b → R (max a b) := fun {a b} ha hb => by
      rcases max_choice a b with e | e <;> rw [e] <;> assumption
    obtain ⟨y, hy⟩ : ∃ y, y = max (max y1 y2) (max y3 y4) := ⟨_, rfl⟩
    have hRy : R y := hy ▸ mx (mx r1 r2) (mx r3 r4)
    have l1 := q1 y hRy (hy ▸ (le_max_left _ _).trans (le_max_left _ _)) hz
    have l2 := q2 y hRy (hy ▸ (le_max_right _ _).trans (le_max_left _ _)) hz
    have l3 := q3 y hRy (hy ▸ (le_max_left _ _).trans (le_max_right _ _)) hz
    have l4 := q4 y hRy (hy ▸ (le_max_right _ _).trans (le_max_right _ _)) hz
    have := bilin (a := co + (2 * al * w0 + be * (cExt : ℝ)) * ti - z * (-K0 + (cExt : ℝ) * (f * Bi) - (cExt : ℝ) * Bi * y))
      (b := be * ti / 2 - z * (1 / 2 - f * Bi / 2 - (1 - Bi / 2) * y)) (c := -(be * ti) - z * (-(f * Bi) + Bi * y))
      (by linarith) (by linarith) (by linarith) (by linarith) a1 a2 b1 b2
    have h := mul_le_mul_of_nonneg_left (hR y hRy).2 hz.le
    linarith

/-! ## One corner at one root -/

theorem chn_mem {X : ℤ} : ∀ {a : ℤ} {l : List Pc} {n : ℝ}, chn X a l = true → m1 a ≤ n → n ≤ m1 X →
    (m1 a < n ∨ l ≠ []) → ∃ p ∈ l, m1 p.lo ≤ n ∧ n ≤ m1 p.hi := by
  have mono : ∀ {a b : ℤ}, a ≤ b → m1 a ≤ m1 b := fun h => by
    unfold m1; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  intro a l
  induction l generalizing a with
  | nil =>
    intro n h h1 h2 h3
    simp only [chn, nn_iff] at h
    have := mono (by linarith : X ≤ a)
    rcases h3 with h3 | h3
    · linarith
    · exact absurd rfl h3
  | cons p t ih =>
    intro n h h1 h2 _
    simp only [chn, Bool.and_eq_true, nn_iff, ps_iff] at h
    obtain ⟨⟨h4, -⟩, h5⟩ := h
    rcases le_or_gt n (m1 p.hi) with g | g
    · exact ⟨p, List.mem_cons_self, (mono (by linarith)).trans h1, g⟩
    · obtain ⟨q, hq, h⟩ := ih h5 g.le h2 (Or.inl g)
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

variable {k : ℕ} {W : WeightedK4Free k} {v : Fin k}

/-- The facts of a sign leaf used at every root. -/
structure Ctx (W : WeightedK4Free k) (x : Sg) (B : Bounds) : Prop where
  hF : W.FailsStrict (cExt : ℝ)
  hI : InBounds W B
  A : B.h1 - 1 / 2 = m1 x.A
  Wh : B.W_hi = m1 x.W
  U : B.U = m2 x.U
  s : B.s = m1 x.s
  hW : 0 < m1 x.W
  hU : m2 x.U ≤ m1 x.R * m1 x.W
  s2 : 2 * B.s ≤ 1 - B.h1
  As : 0 ≤ m1 x.A + m1 x.s
  r0 : 0 < m1 x.r
  r2 : m1 x.r < 1 / 2
  Xr : m1 x.X ≤ m1 x.r
  gap : (B.E / 2 - FVal) * (1 - 2 * m1 x.r) < FVal * m1 x.r ^ 2
  sl0 : 0 < m1 x.sl
  sl : B.E - 2 * FVal * (1 - m1 x.r) ≤ m1 x.sl

/-- The price argument: plain, or clamped. -/
noncomputable def phi (x : Sg) (z : ℝ) : ℝ :=
  bif x.cap then max (-(m1 x.A + m1 x.s)) (min (m1 x.A + m1 x.s) z) else z

theorem pc_sound {x : Sg} {B : Bounds} (H : Ctx W x B) (hv : ¬ W.deg v < 1 / 2) {st : Bool}
    (hst : st = true → 0 < B.s ∧ (aVal W + B.s) * WCoord W ≤ W.uMass ∧ B.h1 - 1 / 2 ≤ 1 / 2 - B.s) {e : ℤ} {c : Corner}
    {p : Pc} (hp : pcOK x st e c p = true) {n : ℝ} (hn : n = degH W v - (W.deg v - 1 / 2)) (hA : -m1 x.A ≤ n)
    (hX : degH W v ≤ m1 x.X) (h1 : m1 p.lo ≤ n) (h2 : n ≤ m1 p.hi) :
    ∃ y, Red W v (m1 x.r) y ∧ 0 < degH W v * (degH W v - n) - (m1 x.al * degH W v + m1 x.be * (degH W v - n)) + m2 c.g
      - (1 + m1 x.pr * ((degH W v - n) * phi x (2 * n + m1 x.A - m1 x.s))) *
        (m2 c.K + m2 c.G * ((m1 x.r - degH W v) * (degL W v)⁻¹) - (m1 e + m2 c.G * (degL W v)⁻¹) * y) := by
  have hx0 : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
  have hnx : n ≤ degH W v := by rw [hn]; linarith
  have hdeg := degH_add_degL W v
  have hB : degL W v = 1 / 2 - n := by rw [hn]; linarith
  have hBp : 0 < degL W v := by rw [hB]; linarith [H.Xr, H.r2]
  have hxr : degH W v ≤ m1 x.r := hX.trans H.Xr
  have low : n ≤ m1 x.s → phi x (2 * n + m1 x.A - m1 x.s) = 2 * n + m1 (x.A - x.s) := fun h => by
    have e : m1 (x.A - x.s) = m1 x.A - m1 x.s := by unfold m1; push_cast; ring
    unfold phi
    cases x.cap
    · rw [Bool.cond_false, e]; ring
    · rw [Bool.cond_true, min_eq_right (by linarith), max_eq_right (by linarith), e]; ring
  have le1 : ∀ {a b : ℤ}, 0 ≤ b - a → m1 a ≤ m1 b := fun h => by
    unfold m1; exact div_le_div_of_nonneg_right (by exact_mod_cast sub_nonneg.mp h) (by norm_num)
  have flat : ∀ {z J a b : ℤ}, flT x.al x.be x.pr c.g x.X x.r c.G c.K z J a b = true → m1 a ≤ n → n ≤ m1 b →
      phi x (2 * n + m1 x.A - m1 x.s) = z * n + m1 J →
      ∃ y, Red W v (m1 x.r) y ∧
      0 < degH W v * (degH W v - n) - (m1 x.al * degH W v + m1 x.be * (degH W v - n)) + m2 c.g
      - (1 + m1 x.pr * ((degH W v - n) * phi x (2 * n + m1 x.A - m1 x.s))) *
        (m2 c.K + m2 c.G * ((m1 x.r - degH W v) * (degL W v)⁻¹) - (m1 e + m2 c.G * (degL W v)⁻¹) * y) := fun {z J a b} hf h1 h2 hz => by
    obtain ⟨t, t0, t1, ht⟩ := exT h1 h2
    have h := flT_sound hf t0 t1 ht hx0 hnx hX
    refine ⟨0, red_zero H.hF hv H.hI.e_hi H.r0 H.r2 hxr H.gap, ?_⟩
    rw [hz]
    refine lt_of_lt_of_eq (div_pos h hBp) ?_
    unfold rF
    rw [← hB]
    field_simp
    ring
  cases p with
  | fl a b =>
    simp only [pcOK, Bool.and_eq_true] at hp
    refine flat hp.2 h1 h2 ?_
    cases hc : x.cap with
    | true =>
      have h := hp.1
      rw [hc, Bool.cond_true, nn_iff] at h
      rw [low (h2.trans (le1 h))]; push_cast; ring
    | false => unfold phi; rw [hc, Bool.cond_false]; unfold m1; push_cast; ring
  | pl a b =>
    simp only [pcOK, Bool.and_eq_true, nn_iff] at hp
    obtain ⟨⟨hc, hs⟩, hf⟩ := hp
    refine flat hf h1 h2 ?_
    have hs := (le1 hs).trans h1
    have e : m1 (x.A + x.s) = m1 x.A + m1 x.s := by unfold m1; push_cast; ring
    unfold phi
    have hAs := H.As
    rw [hc, Bool.cond_true, min_eq_left (by linarith), max_eq_right (by linarith), e]; push_cast; ring
  | sh kd a b pa pb qa qb d u =>
    simp only [pcOK, Bool.and_eq_true, nn_iff, ps_iff] at hp
    obtain ⟨⟨⟨⟨⟨hs, hd⟩, hu⟩, s1⟩, s2⟩, hT⟩ := hp
    have hd : (0 : ℝ) < d := by exact_mod_cast hd
    have hu : (0 : ℝ) < u := by exact_mod_cast hu
    obtain ⟨t, t0, t1, ht⟩ := exT h1 h2
    have hns : n ≤ m1 x.s := h2.trans (le1 hs)
    obtain ⟨hP, hsv⟩ := savI_sound hst s1 s2 t0 t1 ht rfl
    have h := shT_sound hT t0 t1 ht hx0 hnx hX
    rw [← low hns, ← hB] at h
    set P := m2 pa + (m2 pb - m2 pa) * t
    have hsave := save_sound H.hF H.hI hv hn H.s2 (by rw [H.Wh]; exact H.hW)
      (by rw [H.U, H.Wh]; exact H.hU) (by rw [H.s]; exact hns)
      (by rw [H.A, H.Wh, H.U, H.s]; rw [H.A, H.s] at hsv; exact hsv)
    refine ⟨_, red_short H.hF H.hI hv H.r0 H.r2 hxr H.gap H.sl0 H.sl hd hu hP hsave, ?_⟩
    have hf0 : 0 ≤ m1 x.r - degH W v := by linarith
    have hD : 0 < ((d : ℝ) + u) ^ 2 * m1 x.sl * (degL W v * degL W v) + 4 * d * (d + u) * (P * (m1 x.r - degH W v)) := by
      have := H.sl0
      positivity
    refine lt_of_lt_of_eq (div_pos h (mul_pos hBp hD)) ?_
    unfold rS
    rw [pow_two (degL W v)]
    set D := ((d : ℝ) + u) ^ 2 * m1 x.sl * (degL W v * degL W v) + 4 * d * (d + u) * (P * (m1 x.r - degH W v))
    field_simp

/-! ## Soundness -/

theorem phi_odd (x : Sg) (a b : ℝ) (h : 0 ≤ a + b) : 0 ≤ phi x a + phi x b := by
  unfold phi
  cases x.cap
  · exact h
  · simp only [Bool.cond_true]
    set M := m1 x.A + m1 x.s
    have p := le_max_left (-M) (min M a); have p' := le_max_right (-M) (min M a)
    have q := le_max_left (-M) (min M b); have q' := le_max_right (-M) (min M b)
    rcases le_total M a with g | g
    · rw [min_eq_left g] at p' ⊢; linarith
    · rcases le_total M b with g' | g'
      · rw [min_eq_left g'] at q' ⊢; linarith
      · rw [min_eq_right g] at p' ⊢; rw [min_eq_right g'] at q' ⊢; linarith

theorem sg_sound {c : Cell} (hF : W.FailsStrict (cExt : ℝ)) (hc : c.ok = true) (I : In W c) {x : Sg}
    (h : x.ok c = true) : False := by
  have M := num_of_in hF hc I
  have hl := lam_half I M
  have hl1 := lam_one I M
  have ha : 0 < aVal W := sub_pos.mpr hl
  have ht : 0 < tVal W := by unfold tVal; linarith
  simp only [Sg.ok, Bool.and_eq_true, decide_eq_true_eq, nn_iff, ps_iff] at h
  obtain ⟨⟨⟨⟨hj, hf⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i1, i2⟩, i3⟩, i4⟩, i5⟩, i6⟩, i7⟩, i8⟩, i9⟩, i10⟩, i11⟩⟩, a1, a2, a3, a4, a5, a6, a7⟩,
    ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩⟩ := h
  have a1 : ((mil x.A : ℚ) : ℝ) = ((c.h - 1 / 2 : ℚ) : ℝ) := by rw [a1]
  have a2 := le_real a2; have a3 := le_real a3; have a4 := le_real a4; have a5 := le_real a5
  have a6 := lt_real a6; have a7 := le_real a7
  push_cast [FQ_cast, mil_cast, mi2_cast] at a1 a2 a3 a4 a5 a6 a7
  have i1' : 0 ≤ m1 x.al := by have : (0 : ℝ) ≤ x.al := by exact_mod_cast i1
                               unfold m1; positivity
  have i2 : 0 ≤ m1 x.be := by have : (0 : ℝ) ≤ x.be := by exact_mod_cast i2
                              unfold m1; positivity
  have i3 : 0 ≤ m1 x.pr := by have : (0 : ℝ) ≤ x.pr := by exact_mod_cast i3
                              unfold m1; positivity
  have i4 : 0 < m1 x.W := by have : (0 : ℝ) < x.W := by exact_mod_cast i4
                             unfold m1; positivity
  have i5 : 0 < m1 x.X := by have : (0 : ℝ) < x.X := by exact_mod_cast i5
                             unfold m1; positivity
  have i8 : 0 < m1 x.sl := by have : (0 : ℝ) < x.sl := by exact_mod_cast i8
                              unfold m1; positivity
  have i11 : 0 ≤ m1 x.A := by have : (0 : ℝ) ≤ x.A := by exact_mod_cast i11
                              unfold m1; positivity
  have i6 : (0 : ℝ) ≤ x.r - x.X := by exact_mod_cast i6
  have i7 : (0 : ℝ) < 500000 - x.r := by exact_mod_cast i7
  have i9 : (0 : ℝ) ≤ x.R * x.W - x.U := by exact_mod_cast i9
  have i10 : (0 : ℝ) ≤ x.A + x.s := by exact_mod_cast i10
  rw [of1 x.r, of1 x.X] at i6; rw [of1 x.r] at i7; rw [of1 x.R, of1 x.W, of2 x.U] at i9; rw [of1 x.A, of1 x.s] at i10
  have hJ := j_sound hF I M hj
  have hτ := f_sound hF I M hf
  rw [mil_cast] at hτ
  let B : Bounds := { bd c ((x.j.val : ℚ) : ℝ) (m1 x.s) with W_hi := m1 x.W, U := m2 x.U }
  have hI : InBounds W B := { inB I M hJ hτ with W_hi := M.half |> fun _ => I.Wt.trans a2, u_hi := M.U.trans a3 }
  have C : Ctx W x B := ⟨hF, hI, a1.symm, rfl, rfl, rfl, i4, by linarith, a5, by linarith, by linarith, by linarith, by linarith, a6, i8, a7⟩
  have hst : x.st c = true → 0 < B.s ∧ (aVal W + B.s) * WCoord W ≤ W.uMass ∧ B.h1 - 1 / 2 ≤ 1 / 2 - B.s := by
    intro h
    simp only [Sg.st, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h1 : (0 : ℝ) < x.s := by exact_mod_cast h1
    have h2 := le_real h2
    push_cast [mil_cast] at h2
    have h3 : (x.A : ℝ) ≤ 500000 - x.s := by exact_mod_cast h3
    rw [of1 x.s] at h1 h3
    rw [of1 x.A] at h3
    have h1 : 0 < m1 x.s := by linarith
    refine ⟨h1, ?_, ?_⟩
    · change (aVal W + m1 x.s) * WCoord W ≤ W.uMass
      rw [(coord W hl).1]
      linarith [mul_le_mul_of_nonneg_left I.Wt h1.le, I.v]
    · change (c.h : ℝ) - 1 / 2 ≤ 1 / 2 - m1 x.s
      linarith
  -- the lower bound for the mean
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = (cExt : ℝ) + (W.lam - 1 / 2) * (((c.w' : ℚ) : ℝ) - 1 / 2) := ⟨_, rfl⟩
  have hw : w0 ≤ W.wMass := by
    have h0 := w_identity W hl
    have := mul_le_mul_of_nonneg_left M.w' ha.le
    rw [hw0]
    unfold aVal at this h0; linarith
  obtain ⟨t, t0, t1, hlt⟩ := exT I.l I.h
  have hZ := eps_add_G_eq_Z W
  -- a corner at a root
  have cr : ∀ {e : ℤ} {ε Q : ℚ} {d : Corner}, crnOK c x (x.st c) e ε Q d = true → 0 < (ε : ℝ) → ∀ v, ¬ W.deg v < 1 / 2 →
      CnOK (Red W v (m1 x.r)) (degH W v * (W.deg v - 1 / 2) - (m1 x.al * degH W v + m1 x.be * (W.deg v - 1 / 2)))
        (1 + m1 x.pr * ((W.deg v - 1 / 2) * phi x (2 * (degH W v - (W.deg v - 1 / 2)) + (B.h1 - 1 / 2) - B.s)))
        (m1 x.r - degH W v) (degL W v)⁻¹ (FVal * (1 - m1 x.r) ^ 2) (m1 x.al) (m1 x.be) w0 (tVal W)⁻¹ ε Q := by
    intro e ε Q d hd hε v hv
    simp only [crnOK, Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨⟨⟨⟨b0, b1, b2, b3, b4, b5⟩, hz⟩, hch⟩, hps⟩ := hd
    have b0 : (ε : ℝ) = m1 e := by rw [b0, mil_cast]
    have b1 := le_real b1; have b2 := le_real b2; have b3 := le_real b3; have b4 := le_real b4; have b5 := le_real b5
    push_cast [FQ_cast, mil_cast, mi2_cast] at b1 b2 b3 b4 b5
    have hx0 : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
    have hxX : degH W v ≤ m1 x.X := by
      have := hJ v hv; unfold tVal at this; linarith [I.l]
    have hdeg := degH_add_degL W v
    have hv' := not_lt.mp hv
    obtain ⟨n, hn⟩ : ∃ n, n = degH W v - (W.deg v - 1 / 2) := ⟨_, rfl⟩
    have hY : W.deg v - 1 / 2 = degH W v - n := by rw [hn]; ring
    have hAn : -m1 x.A ≤ n := by have := degL_le_lam W v; linarith [I.h]
    have hBp : 0 < degL W v := by linarith
    have hco := zt_sound i1 hz hx0 hxX hAn (by linarith)
    have hneg : m1 (-x.A) = -m1 x.A := by unfold m1; push_cast; ring
    obtain ⟨p, hp, l1, l2⟩ := chn_mem (n := n) hch (by rw [hneg]; exact hAn) (by linarith)
      (by
        by_contra hcon
        push Not at hcon
        rw [hcon.2] at hch
        simp only [chn, nn_iff] at hch
        have : (0 : ℝ) ≤ -x.A - x.X := by exact_mod_cast hch
        rw [of1 x.A, of1 x.X] at this
        linarith)
    obtain ⟨y, hy, hm⟩ := pc_sound C hv hst (List.all_eq_true.mp hps p hp) hn hAn hxX l1 l2
    refine ⟨m2 d.g, m2 d.G, m2 d.K, b1, b2, ?_, ?_, ?_, y, hy, ?_⟩
    · rw [← div_eq_mul_inv, le_div_iff₀ ht]
      have := mix b3 b4 t0 t1
      have e1 : tVal W = 1 - ((c.l : ℝ) + ((c.h : ℝ) - c.l) * t) := by unfold tVal; rw [← hlt]
      rw [hw0, e1, hlt]
      linarith
    · have h1 : 0 ≤ (ε : ℝ) * degL W v + ((cExt : ℝ) - ε / 2 - Q) := by
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / 2 - m1 x.X ≤ degL W v) hε.le
        linarith
      have h2 := mul_nonneg h1 (inv_nonneg.mpr hBp.le)
      have h3 := mul_inv_cancel₀ hBp.ne'
      have h4 : ((ε : ℝ) * degL W v + ((cExt : ℝ) - ε / 2 - Q)) * (degL W v)⁻¹
          = ε * (degL W v * (degL W v)⁻¹) + ((cExt : ℝ) - ε / 2 - Q) * (degL W v)⁻¹ := by ring
      rw [h4, h3, mul_one] at h2
      exact h2
    · rw [hY]; exact hco
    · rw [hY, C.A, C.s, b0]
      have e1 : 2 * (degH W v - (degH W v - n)) + m1 x.A - m1 x.s = 2 * n + m1 x.A - m1 x.s := by ring
      rw [e1]
      exact hm
  have he0 : (0 : ℝ) < c.e := by have := Scaled.F_pos; linarith [M.e2]
  have hE0 : (0 : ℝ) < c.E := by linarith [I.e, I.E]
  have fin : ∀ v, ¬ W.deg v < 1 / 2 → _ := fun v hv =>
    join4 (R := Red W v (m1 x.r)) (T := highT W v) (γ := (2 * m1 x.al * W.wMass + m1 x.be * ZVal W) / tVal W)
      (inv_nonneg.mpr (by linarith [degH_add_degL W v, not_lt.mp hv, hJ v hv, I.l, (by unfold tVal; rfl : tVal W = 1 - W.lam)] :
        0 ≤ degL W v))
      (by unfold highT
          refine Finset.sum_nonneg fun u _ => ?_
          split_ifs with h
          · exact mul_nonneg (W.w_nonneg u) (by linarith [not_lt.mp h.2])
          · exact le_rfl)
      (fun y hy => ⟨hy.2.1, hy.2.2.trans (le_of_eq (by unfold QCoord CVal; ring))⟩)
      (cr k1 he0 v hv) (cr k2 he0 v hv) (cr k3 hE0 v hv) (cr k4 hE0 v hv) I.e I.E I.v I.V
      (by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr ht.le)
        have h1 := mul_le_mul_of_nonneg_left hw i1'
        rw [← hZ]
        unfold QCoord CVal
        linarith)
  refine sign_leaf_false W B (m1 x.al) (m1 x.be) (m1 x.pr) ((2 * m1 x.al * W.wMass + m1 x.be * ZVal W) / tVal W)
    (highT W) (phi x) hF hI i1' i2 i3 (phi_odd x) le_rfl ?_ (fun v _ => le_rfl) ?_
  · intro v _
    unfold highT
    refine Finset.sum_nonneg fun u _ => ?_
    split_ifs with h
    · exact mul_nonneg (W.w_nonneg u) (by linarith [not_lt.mp h.2])
    · exact le_rfl
  · intro v hv
    obtain ⟨h1, h2⟩ := fin v hv
    exact ⟨by linarith, by linarith⟩

end DHK4.Cover.Cov
