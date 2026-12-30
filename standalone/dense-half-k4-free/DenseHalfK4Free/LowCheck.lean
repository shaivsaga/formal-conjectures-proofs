module

public import DenseHalfK4Free.VertexCaps

/-!
# Theorem L, step 1: checker for the piecewise linear cap tables, with soundness

A table piece on `[d0, d1]` states the cap `S ≤ d (u0 + (u1 - u0) (d - d0) / (d1 - d0))`. If every vertex satisfies its cap, the
dual polynomial (multipliers `y3, al, be`) is negative at every vertex, against `theta_sum_nonneg`. For fixed `d` it is affine
in `a ∈ [0, d]`, so each piece gives two quadratics in `d`, whose maxima are checked exactly.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace Low

structure Piece where
  d0 : ℚ
  d1 : ℚ
  u0 : ℚ
  u1 : ℚ

structure Cert where
  m0 : ℚ
  m1 : ℚ
  y3 : ℚ
  al : ℚ
  be : ℚ
  L : List Piece
  H : List Piece

/-- Slope of the cap. -/
def Piece.s (p : Piece) : ℚ := (p.u1 - p.u0) / (p.d1 - p.d0)
/-- The cap on the mean degree of the neighbours. -/
noncomputable def Piece.mu (p : Piece) (d : ℝ) : ℝ := p.u0 + p.s * (d - p.d0)

/-- `A d² + B d + C < 0` on `[d0, d1]`. -/
def quadNeg (A B C d0 d1 : ℚ) : Bool :=
  (decide (0 ≤ A) && decide (A * d0 * d0 + B * d0 + C < 0) && decide (A * d1 * d1 + B * d1 + C < 0)) ||
  (decide (A ≤ 0) && decide (2 * A * d0 + B ≤ 0) && decide (A * d0 * d0 + B * d0 + C < 0)) ||
  (decide (A ≤ 0) && decide (0 ≤ 2 * A * d1 + B) && decide (A * d1 * d1 + B * d1 + C < 0)) ||
  (decide (A < 0) && decide (B * B < 4 * A * C))

theorem quadNeg_sound {A B C d0 d1 : ℚ} (h : quadNeg A B C d0 d1 = true) {d : ℝ} (h0 : (d0 : ℝ) ≤ d)
    (h1 : d ≤ d1) : (A : ℝ) * d ^ 2 + B * d + C < 0 := by
  unfold quadNeg at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨⟨hA, e0⟩, e1⟩ | ⟨⟨hA, hs⟩, e0⟩) | ⟨⟨hA, hs⟩, e1⟩) | ⟨hA, hD⟩
  · have hA' : (0 : ℝ) ≤ A := by exact_mod_cast hA
    have e0' : (A : ℝ) * d0 * d0 + B * d0 + C < 0 := by exact_mod_cast e0
    have e1' : (A : ℝ) * d1 * d1 + B * d1 + C < 0 := by exact_mod_cast e1
    rcases le_total 0 ((A : ℝ) * (d + d1) + B) with hs | hs
    · have := mul_nonneg (sub_nonneg.mpr h1) hs; linarith
    · have h2 : (A : ℝ) * (d + d0) + B ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (h0.trans h1) hA'; linarith
      have := mul_nonneg (sub_nonneg.mpr h0) (neg_nonneg.mpr h2); linarith
  · have hA' : (A : ℝ) ≤ 0 := by exact_mod_cast hA
    have e0' : (A : ℝ) * d0 * d0 + B * d0 + C < 0 := by exact_mod_cast e0
    have hs' : 2 * (A : ℝ) * d0 + B ≤ 0 := by exact_mod_cast hs
    have h2 := mul_nonneg (sub_nonneg.mpr h0) (neg_nonneg.mpr hs')
    have h3 := mul_nonneg (neg_nonneg.mpr hA') (sq_nonneg (d - d0))
    linarith
  · have hA' : (A : ℝ) ≤ 0 := by exact_mod_cast hA
    have e1' : (A : ℝ) * d1 * d1 + B * d1 + C < 0 := by exact_mod_cast e1
    have hs' : 0 ≤ 2 * (A : ℝ) * d1 + B := by exact_mod_cast hs
    have h2 := mul_nonneg (sub_nonneg.mpr h1) hs'
    have h3 := mul_nonneg (neg_nonneg.mpr hA') (sq_nonneg (d - d1))
    linarith
  · have hA' : (A : ℝ) < 0 := by exact_mod_cast hA
    have hD' : (B : ℝ) * B < 4 * A * C := by exact_mod_cast hD
    by_contra hcon
    push Not at hcon
    have := mul_nonneg (neg_nonneg.mpr hA'.le) hcon
    nlinarith [sq_nonneg (2 * (A : ℝ) * d + B)]

/-- The pieces cover `[lo, hi]`, in order. -/
def covers (hi : ℚ) : ℚ → List Piece → Bool
  | lo, [] => decide (hi ≤ lo)
  | lo, p :: ps => decide (p.d0 ≤ lo) && covers hi p.d1 ps

theorem covers_lt {hi : ℚ} : ∀ {ps : List Piece} {lo : ℚ}, covers hi lo ps = true → ∀ {d : ℝ}, (lo : ℝ) < d → d ≤ hi →
    ∃ p ∈ ps, (p.d0 : ℝ) ≤ d ∧ d ≤ p.d1
  | [], lo, h, d, h0, h1 => by
    have : (hi : ℝ) ≤ lo := by exact_mod_cast of_decide_eq_true h
    linarith
  | p :: ps, lo, h, d, h0, h1 => by
    unfold covers at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 : (p.d0 : ℝ) ≤ lo := by exact_mod_cast h.1
    rcases le_or_gt d p.d1 with h3 | h3
    · exact ⟨p, List.mem_cons_self, h2.trans h0.le, h3⟩
    · obtain ⟨q, hq, hq'⟩ := covers_lt h.2 h3 h1
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

theorem covers_le {hi lo : ℚ} (hlt : lo < hi) {ps : List Piece} (h : covers hi lo ps = true) (hne : ∀ p ∈ ps, p.d0 < p.d1)
    {d : ℝ} (h0 : (lo : ℝ) ≤ d) (h1 : d ≤ hi) : ∃ p ∈ ps, (p.d0 : ℝ) ≤ d ∧ d ≤ p.d1 := by
  cases ps with
  | nil => exact absurd (of_decide_eq_true h) (not_le.mpr hlt)
  | cons p ps =>
    unfold covers at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 : (p.d0 : ℝ) ≤ lo := by exact_mod_cast h.1
    rcases le_or_gt d p.d1 with h3 | h3
    · exact ⟨p, List.mem_cons_self, h2.trans h0, h3⟩
    · obtain ⟨q, hq, hq'⟩ := covers_lt h.2 h3 h1
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

/-- On `L`: the two quadratics at `a = 0` and `a = d`. -/
def okL (c : Cert) (p : Piece) : Bool :=
  decide (p.d0 < p.d1) &&
  quadNeg (-c.al + c.be * p.s) (1 - c.y3 + c.be * (p.u0 - p.s * p.d0)) (-c.m0) p.d0 p.d1 &&
  quadNeg (-c.be + c.be * p.s) (1 + c.be * (p.u0 - p.s * p.d0)) (-c.m0) p.d0 p.d1

/-- On `H`. -/
def okH (c : Cert) (p : Piece) : Bool :=
  decide (p.d0 < p.d1) &&
  quadNeg (-c.al + c.al * p.s) (1 + c.al * (p.u0 - p.s * p.d0)) (-c.m0) p.d0 p.d1 &&
  quadNeg (-c.be + c.al * p.s) (1 + c.y3 + c.al * (p.u0 - p.s * p.d0)) (-c.m0) p.d0 p.d1

def checkCert (c : Cert) : Bool :=
  decide (0 ≤ c.al) && decide (0 ≤ c.be) && c.L.all (okL c) && c.H.all (okH c) &&
  covers (1 / 2) (26 / 100) c.L && covers 1 (1 / 2) c.H

/-- If `x + t y < 0` at `t = 0` and `t = d` then on `[0, d]`. -/
theorem affine_neg {x y t d : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ d) (hx : x < 0) (hd : x + d * y < 0) : x + t * y < 0 := by
  rcases le_total 0 y with hy | hy
  · have := mul_le_mul_of_nonneg_right h1 hy; linarith
  · have := mul_nonpos_of_nonneg_of_nonpos h0 hy; linarith

/-- The cap of the piece holds at `v`. -/
def Piece.Holds {k : ℕ} (W : WeightedK4Free k) (v : Fin k) (p : Piece) : Prop :=
  (p.d0 : ℝ) ≤ W.deg v → W.deg v ≤ p.d1 → W.S v ≤ W.deg v * p.mu (W.deg v)

/-- **Step 1.** An accepted table whose caps hold at every vertex excludes the graph. The caps are used through the
identity `Σ_v w_v Θ(v) = 0`, so this is a statement about the graph and not about the table. -/
theorem checkCert_sound {c : Cert} (h : checkCert c = true) {k : ℕ} (W : WeightedK4Free k)
    (hdeg : W.HasMinDeg (dMin : ℝ)) (hm : (c.m0 : ℝ) ≤ W.density)
    (hL : ∀ v, 0 < W.w v → W.deg v < 1 / 2 → ∀ p ∈ c.L, p.Holds W v)
    (hH : ∀ v, 0 < W.w v → 1 / 2 ≤ W.deg v → ∀ p ∈ c.H, p.Holds W v) : False := by
  unfold checkCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hal, hbe⟩, hokL⟩, hokH⟩, hcL⟩, hcH⟩ := h
  have hal' : (0 : ℝ) ≤ c.al := by exact_mod_cast hal
  have hbe' : (0 : ℝ) ≤ c.be := by exact_mod_cast hbe
  have hneL : ∀ p ∈ c.L, p.d0 < p.d1 := fun p hp => by
    have := hokL p hp; unfold okL at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1
  have hneH : ∀ p ∈ c.H, p.d0 < p.d1 := fun p hp => by
    have := hokH p hp; unfold okH at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1
  have tL : ∀ v, 0 < W.w v → W.deg v < 1 / 2 → W.thetaL c.y3 c.al c.be 0 v < 0 := by
    intro v hw hd
    have hlo : ((26 / 100 : ℚ) : ℝ) ≤ W.deg v := le_trans (by norm_num [dMin]) (hdeg v hw)
    obtain ⟨p, hp, hp0, hp1⟩ := covers_le (by norm_num) hcL hneL hlo (by push_cast; linarith)
    have hS := mul_le_mul_of_nonneg_left (hL v hw hd p hp hp0 hp1) hbe'
    have hq := hokL p hp
    unfold okL at hq
    simp only [Bool.and_eq_true] at hq
    have q0 := quadNeg_sound hq.1.2 hp0 hp1
    have q1 := quadNeg_sound hq.2 hp0 hp1
    push_cast at q0 q1
    have hsum := W.deg_eq_add v
    have hb : W.b v = W.deg v - W.a v := by linarith
    have ha1 : W.a v ≤ W.deg v := by have := W.b_nonneg v; linarith
    unfold WeightedK4Free.thetaL
    rw [hb]
    have := affine_neg (x := W.deg v - W.density - c.y3 * W.deg v - c.al * (W.deg v * W.deg v)
        + c.be * (W.deg v * p.mu (W.deg v)))
      (y := c.y3 + c.al * W.deg v - c.be * W.deg v) (W.a_nonneg v) ha1
      (by unfold Piece.mu; linarith) (by unfold Piece.mu; linarith)
    linarith
  have tH : ∀ v, 0 < W.w v → 1 / 2 ≤ W.deg v → W.thetaH c.y3 c.al c.be 0 0 v < 0 := by
    intro v hw hd
    obtain ⟨p, hp, hp0, hp1⟩ := covers_le (by norm_num) hcH hneH (d := W.deg v) (by push_cast; linarith)
      (by push_cast; exact W.deg_le_one v)
    have hS := mul_le_mul_of_nonneg_left (hH v hw hd p hp hp0 hp1) hal'
    have hq := hokH p hp
    unfold okH at hq
    simp only [Bool.and_eq_true] at hq
    have q0 := quadNeg_sound hq.1.2 hp0 hp1
    have q1 := quadNeg_sound hq.2 hp0 hp1
    push_cast at q0 q1
    have hsum := W.deg_eq_add v
    have hb : W.b v = W.deg v - W.a v := by linarith
    have ha1 : W.a v ≤ W.deg v := by have := W.b_nonneg v; linarith
    unfold WeightedK4Free.thetaH
    rw [hb]
    have := affine_neg (x := W.deg v - W.density - c.al * (W.deg v * W.deg v)
        + c.al * (W.deg v * p.mu (W.deg v)))
      (y := c.y3 + c.al * W.deg v - c.be * W.deg v) (W.a_nonneg v) ha1
      (by unfold Piece.mu; linarith) (by unfold Piece.mu; linarith)
    linarith
  -- sum over the vertices
  have hsum := W.theta_sum_nonneg c.y3 c.al c.be 0 0 le_rfl le_rfl
  rw [← Finset.sum_add_distrib] at hsum
  have hterm : ∀ v, 0 < W.w v → W.lo v * W.thetaL c.y3 c.al c.be 0 v + W.hi v * W.thetaH c.y3 c.al c.be 0 0 v < 0 := by
    intro v hw
    unfold WeightedK4Free.lo WeightedK4Free.hi
    split_ifs with hd
    · have := mul_neg_of_pos_of_neg hw (tL v hw hd); linarith
    · have := mul_neg_of_pos_of_neg hw (tH v hw (not_lt.mp hd)); linarith
  have hle : ∀ v, W.lo v * W.thetaL c.y3 c.al c.be 0 v + W.hi v * W.thetaH c.y3 c.al c.be 0 0 v ≤ 0 := by
    intro v
    rcases (W.w_nonneg v).eq_or_lt with hw | hw
    · have h1 := W.lo_nonneg v; have h2 := W.hi_nonneg v; have h3 := W.lo_add_hi v
      have h4 : W.lo v = 0 := by linarith
      have h5 : W.hi v = 0 := by linarith
      simp [h4, h5]
    · exact (hterm v hw).le
  obtain ⟨v, hv⟩ : ∃ v, 0 < W.w v := by
    by_contra hno
    push Not at hno
    have := W.w_sum
    have h0 : ∑ i, W.w i ≤ 0 := Finset.sum_nonpos fun i _ => hno i
    linarith
  have := Finset.sum_lt_sum (fun v _ => hle v) ⟨v, Finset.mem_univ v, hterm v hv⟩
  simp only [Finset.sum_const_zero] at this
  linarith

/-! ### Pieces that already follow from the proved caps -/

/-- The table value is above cap 1, `1 - d/2`, on the whole piece. -/
def byCap1 (p : Piece) : Bool :=
  decide (p.d0 < p.d1) && decide (1 - p.d0 / 2 ≤ p.u0) && decide (1 - p.d1 / 2 ≤ p.u1)
/-- The table value is above cap 3, `m1 - (2c - 1/8)`, on the whole piece (used on `H` only). -/
def byCap3 (m1 : ℚ) (p : Piece) : Bool :=
  decide (p.d0 < p.d1) && decide (m1 - 151 / 25992 ≤ p.u0) && decide (m1 - 151 / 25992 ≤ p.u1)

/-- A linear function above another at both ends of the piece is above it on the piece. -/
theorem mu_ge {p : Piece} (hne : p.d0 < p.d1) {x y : ℝ} (h0 : x + y * p.d0 ≤ p.u0) (h1 : x + y * p.d1 ≤ p.u1) {d : ℝ}
    (hd0 : (p.d0 : ℝ) ≤ d) (hd1 : d ≤ p.d1) : x + y * d ≤ p.mu d := by
  have hne' : (0 : ℝ) < p.d1 - p.d0 := by have : (p.d0 : ℝ) < p.d1 := by exact_mod_cast hne
                                          linarith
  have hs : (p.s : ℝ) * (p.d1 - p.d0) = p.u1 - p.u0 := by
    unfold Piece.s; push_cast; field_simp
  have e : (p.d1 - p.d0) * (p.mu d - (x + y * d))
      = (p.d1 - d) * (p.u0 - (x + y * p.d0)) + (d - p.d0) * (p.u1 - (x + y * p.d1)) := by
    unfold Piece.mu; linear_combination (d - (p.d0 : ℝ)) * hs
  have h2 : 0 ≤ (p.d1 - p.d0) * (p.mu d - (x + y * d)) := by
    rw [e]; exact add_nonneg (mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr h0))
      (mul_nonneg (sub_nonneg.mpr hd0) (sub_nonneg.mpr h1))
  have := nonneg_of_mul_nonneg_right h2 hne'
  linarith

theorem byCap1_sound {p : Piece} (h : byCap1 p = true) {k : ℕ} (W : WeightedK4Free k) (v : Fin k) : p.Holds W v := by
  intro h0 h1
  unfold byCap1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have e0 : (1 : ℝ) - p.d0 / 2 ≤ p.u0 := by exact_mod_cast h.1.2
  have e1 : (1 : ℝ) - p.d1 / 2 ≤ p.u1 := by exact_mod_cast h.2
  have := mul_le_mul_of_nonneg_left
    (mu_ge h.1.1 (x := 1) (y := -1 / 2) (by linarith) (by linarith) h0 h1) (W.deg_nonneg v)
  have := W.cap1 v
  linarith

theorem byCap3_sound {m1 : ℚ} {p : Piece} (h : byCap3 m1 p = true) {k : ℕ} (W : WeightedK4Free k)
    (hF : W.FailsStrict (cExt : ℝ)) (hm : W.density ≤ m1) {v : Fin k} (hd : 1 / 2 ≤ W.deg v) : p.Holds W v := by
  intro h0 h1
  obtain ⟨M, hM, hFA⟩ := hF
  unfold byCap3 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have e0 : ((m1 - 151 / 25992 : ℚ) : ℝ) ≤ p.u0 := Rat.cast_le.mpr h.1.2
  have e1 : ((m1 - 151 / 25992 : ℚ) : ℝ) ≤ p.u1 := Rat.cast_le.mpr h.2
  push_cast at e0 e1
  have h2 := mul_le_mul_of_nonneg_left
    (mu_ge h.1.1 (x := m1 - 151 / 25992) (y := 0) (by linarith) (by linarith) h0 h1) (W.deg_nonneg v)
  have h3 := W.cap3 hFA hM hd
  have h4 := mul_le_mul_of_nonneg_left hm (W.deg_nonneg v)
  linarith

/-- Pieces that still need B#. -/
def Cert.openL (c : Cert) : List Piece := c.L.filter fun p => !byCap1 p
def Cert.openH (c : Cert) : List Piece := c.H.filter fun p => !(byCap1 p || byCap3 c.m1 p)

end Low
end DenseHalfK4Free
