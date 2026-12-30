module

public import DHK4.Shoulder.Box
public import DHK4.Shoulder.Flo3

/-! Checker, version 3: sign leaves with the saving at constant scale `f` (`HalfPath`, `Save3`).
All polynomial work is done with integers; `D = 10^6`, `F = 151 / 12996`. Computation only. -/

@[expose] public section

namespace DHK4.Shoulder

/-- Signed linear forms and quadratics in `(u, v)`. -/
structure Z1 where
  (a b c : ℤ)

structure Z2 where
  (c00 c10 c01 c20 c11 c02 : ℤ)

namespace Z1

def ev (P : Z1) (u v : ℝ) : ℝ := P.a + P.b * u + P.c * v
def smul (k : ℤ) (P : Z1) : Z1 := ⟨k * P.a, k * P.b, k * P.c⟩
def addc (P : Z1) (k : ℤ) : Z1 := ⟨P.a + k, P.b, P.c⟩
def up (P : Z1) : Z2 := ⟨P.a, P.b, P.c, 0, 0, 0⟩
def mul (P Q : Z1) : Z2 :=
  ⟨P.a * Q.a, P.a * Q.b + P.b * Q.a, P.a * Q.c + P.c * Q.a, P.b * Q.b, P.b * Q.c + P.c * Q.b,
    P.c * Q.c⟩

theorem smul_ev (k : ℤ) (P : Z1) (u v : ℝ) : (P.smul k).ev u v = k * P.ev u v := by
  unfold smul ev; push_cast; ring
theorem addc_ev (P : Z1) (k : ℤ) (u v : ℝ) : (P.addc k).ev u v = P.ev u v + k := by
  unfold addc ev; push_cast; ring

end Z1

namespace Z2

def ev (P : Z2) (u v : ℝ) : ℝ :=
  P.c00 + P.c10 * u + P.c01 * v + P.c20 * u ^ 2 + P.c11 * (u * v) + P.c02 * v ^ 2
def add (P Q : Z2) : Z2 :=
  ⟨P.c00 + Q.c00, P.c10 + Q.c10, P.c01 + Q.c01, P.c20 + Q.c20, P.c11 + Q.c11, P.c02 + Q.c02⟩
def sub (P Q : Z2) : Z2 :=
  ⟨P.c00 - Q.c00, P.c10 - Q.c10, P.c01 - Q.c01, P.c20 - Q.c20, P.c11 - Q.c11, P.c02 - Q.c02⟩
def smul (k : ℤ) (P : Z2) : Z2 :=
  ⟨k * P.c00, k * P.c10, k * P.c01, k * P.c20, k * P.c11, k * P.c02⟩
def addc (P : Z2) (k : ℤ) : Z2 := ⟨P.c00 + k, P.c10, P.c01, P.c20, P.c11, P.c02⟩
/-- Coefficientwise rounding down of `P / d`. -/
def fdiv (P : Z2) (d : ℤ) : Z2 :=
  ⟨P.c00 / d, P.c10 / d, P.c01 / d, P.c20 / d, P.c11 / d, P.c02 / d⟩
def pos (P : Z2) : N2 :=
  ⟨P.c00.toNat, P.c10.toNat, P.c01.toNat, P.c20.toNat, P.c11.toNat, P.c02.toNat⟩
def neg (P : Z2) : N2 :=
  ⟨(-P.c00).toNat, (-P.c10).toNat, (-P.c01).toNat, (-P.c20).toNat, (-P.c11).toNat,
    (-P.c02).toNat⟩

theorem up_ev (P : Z1) (u v : ℝ) : P.up.ev u v = P.ev u v := by
  unfold Z1.up ev Z1.ev; push_cast; ring
theorem mul_ev (P Q : Z1) (u v : ℝ) : (P.mul Q).ev u v = P.ev u v * Q.ev u v := by
  unfold Z1.mul ev Z1.ev; push_cast; ring
theorem add_ev (P Q : Z2) (u v : ℝ) : (P.add Q).ev u v = P.ev u v + Q.ev u v := by
  unfold add ev; push_cast; ring
theorem sub_ev (P Q : Z2) (u v : ℝ) : (P.sub Q).ev u v = P.ev u v - Q.ev u v := by
  unfold sub ev; push_cast; ring
theorem smul_ev (k : ℤ) (P : Z2) (u v : ℝ) : (P.smul k).ev u v = k * P.ev u v := by
  unfold smul ev; push_cast; ring
theorem addc_ev (P : Z2) (k : ℤ) (u v : ℝ) : (P.addc k).ev u v = P.ev u v + k := by
  unfold addc ev; push_cast; ring

theorem fdiv_ev (P : Z2) {d : ℤ} (hd : 0 < d) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (P.fdiv d).ev u v * d ≤ P.ev u v := by
  have h : ∀ q : ℤ, ((q / d : ℤ) : ℝ) * d ≤ q := fun q => by
    exact_mod_cast Int.ediv_mul_le q hd.ne'
  have m := fun (q : ℤ) (z : ℝ) (hz : 0 ≤ z) => mul_le_mul_of_nonneg_right (h q) hz
  have h0 := h P.c00
  have h1 := m P.c10 u hu
  have h2 := m P.c01 v hv
  have h3 := m P.c20 (u ^ 2) (by positivity)
  have h4 := m P.c11 (u * v) (by positivity)
  have h5 := m P.c02 (v ^ 2) (by positivity)
  unfold fdiv ev
  dsimp only
  linarith

theorem toNat_sub (c : ℤ) : ((c.toNat : ℕ) : ℝ) - (((-c).toNat : ℕ) : ℝ) = c := by
  have h := Int.toNat_sub_toNat_neg c
  have := congrArg (Int.cast (R := ℝ)) h
  push_cast at this
  exact this

theorem split_ev (P : Z2) (u v : ℝ) : P.pos.ev u v - P.neg.ev u v = P.ev u v := by
  unfold pos neg N2.ev ev
  dsimp only
  linear_combination toNat_sub P.c00 + toNat_sub P.c10 * u + toNat_sub P.c01 * v +
    toNat_sub P.c20 * u ^ 2 + toNat_sub P.c11 * (u * v) + toNat_sub P.c02 * v ^ 2

end Z2

/-- Quartics, as split pairs, built from `P * Q` and a quadratic. -/
structure Z4 where
  (c00 c10 c01 c20 c11 c02 c30 c21 c12 c03 c40 c31 c22 c13 c04 : ℤ)

namespace Z4

def ev (P : Z4) (u v : ℝ) : ℝ :=
  P.c00 + P.c10 * u + P.c01 * v + P.c20 * u ^ 2 + P.c11 * (u * v) + P.c02 * v ^ 2 +
    P.c30 * u ^ 3 + P.c21 * (u ^ 2 * v) + P.c12 * (u * v ^ 2) + P.c03 * v ^ 3 +
    P.c40 * u ^ 4 + P.c31 * (u ^ 3 * v) + P.c22 * (u ^ 2 * v ^ 2) + P.c13 * (u * v ^ 3) +
    P.c04 * v ^ 4

/-- `k A - t (P Q)`. -/
def comb (k : ℤ) (A : Z2) (t : ℤ) (P Q : Z2) : Z4 :=
  ⟨k * A.c00 - t * (P.c00 * Q.c00),
   k * A.c10 - t * (P.c00 * Q.c10 + P.c10 * Q.c00),
   k * A.c01 - t * (P.c00 * Q.c01 + P.c01 * Q.c00),
   k * A.c20 - t * (P.c00 * Q.c20 + P.c10 * Q.c10 + P.c20 * Q.c00),
   k * A.c11 - t * (P.c00 * Q.c11 + P.c10 * Q.c01 + P.c01 * Q.c10 + P.c11 * Q.c00),
   k * A.c02 - t * (P.c00 * Q.c02 + P.c01 * Q.c01 + P.c02 * Q.c00),
   -(t * (P.c10 * Q.c20 + P.c20 * Q.c10)),
   -(t * (P.c10 * Q.c11 + P.c11 * Q.c10 + P.c01 * Q.c20 + P.c20 * Q.c01)),
   -(t * (P.c10 * Q.c02 + P.c02 * Q.c10 + P.c01 * Q.c11 + P.c11 * Q.c01)),
   -(t * (P.c01 * Q.c02 + P.c02 * Q.c01)),
   -(t * (P.c20 * Q.c20)),
   -(t * (P.c20 * Q.c11 + P.c11 * Q.c20)),
   -(t * (P.c20 * Q.c02 + P.c02 * Q.c20 + P.c11 * Q.c11)),
   -(t * (P.c11 * Q.c02 + P.c02 * Q.c11)),
   -(t * (P.c02 * Q.c02))⟩

theorem comb_ev (k : ℤ) (A : Z2) (t : ℤ) (P Q : Z2) (u v : ℝ) :
    (comb k A t P Q).ev u v = k * A.ev u v - t * (P.ev u v * Q.ev u v) := by
  unfold comb ev Z2.ev; push_cast; ring

def pos (P : Z4) : N4 :=
  ⟨P.c00.toNat, P.c10.toNat, P.c01.toNat, P.c20.toNat, P.c11.toNat, P.c02.toNat, P.c30.toNat,
    P.c21.toNat, P.c12.toNat, P.c03.toNat, P.c40.toNat, P.c31.toNat, P.c22.toNat, P.c13.toNat,
    P.c04.toNat⟩
def neg (P : Z4) : N4 :=
  ⟨(-P.c00).toNat, (-P.c10).toNat, (-P.c01).toNat, (-P.c20).toNat, (-P.c11).toNat,
    (-P.c02).toNat, (-P.c30).toNat, (-P.c21).toNat, (-P.c12).toNat, (-P.c03).toNat,
    (-P.c40).toNat, (-P.c31).toNat, (-P.c22).toNat, (-P.c13).toNat, (-P.c04).toNat⟩

theorem split_ev (P : Z4) (u v : ℝ) : P.pos.ev u v - P.neg.ev u v = P.ev u v := by
  unfold pos neg N4.ev ev
  dsimp only
  linear_combination Z2.toNat_sub P.c00 + Z2.toNat_sub P.c10 * u + Z2.toNat_sub P.c01 * v +
    Z2.toNat_sub P.c20 * u ^ 2 + Z2.toNat_sub P.c11 * (u * v) + Z2.toNat_sub P.c02 * v ^ 2 +
    Z2.toNat_sub P.c30 * u ^ 3 + Z2.toNat_sub P.c21 * (u ^ 2 * v) +
    Z2.toNat_sub P.c12 * (u * v ^ 2) + Z2.toNat_sub P.c03 * v ^ 3 +
    Z2.toNat_sub P.c40 * u ^ 4 + Z2.toNat_sub P.c31 * (u ^ 3 * v) +
    Z2.toNat_sub P.c22 * (u ^ 2 * v ^ 2) + Z2.toNat_sub P.c13 * (u * v ^ 3) +
    Z2.toNat_sub P.c04 * v ^ 4

end Z4

/-! Boxes `[i/n, (i+1)/n] × [j/m, (j+1)/m]`. -/

/-- `P - N ≥ 0` on the box. -/
def ge2 (i n j m : ℕ) (P : N2 × N2) : Bool :=
  let A := (P.1.shU i n).shU j m
  Nat.ble (A.neg ((P.2.shU i n).shU j m)) A.c00

def gt2 (i n j m : ℕ) (P : N2 × N2) : Bool :=
  let A := (P.1.shU i n).shU j m
  Nat.ble (Nat.succ (A.neg ((P.2.shU i n).shU j m))) A.c00

def gt4 (i n j m : ℕ) (P : N4 × N4) : Bool :=
  let A := (P.1.shU i n).shU j m
  Nat.ble (Nat.succ (A.neg ((P.2.shU i n).shU j m))) A.c00

/-- Membership of `(u, v)` in the box. -/
structure InB (i n j m : ℕ) (u v : ℝ) : Prop where
  n0 : 0 < n
  m0 : 0 < m
  u0 : (i : ℝ) ≤ n * u
  u1 : (n : ℝ) * u ≤ i + 1
  v0 : (j : ℝ) ≤ m * v
  v1 : (m : ℝ) * v ≤ j + 1

theorem box2 {i n j m : ℕ} {u v : ℝ} (B : InB i n j m u v) (P N : N2) :
    (((P.shU i n).shU j m).c00 : ℝ) - ((((P.shU i n).shU j m).neg ((N.shU i n).shU j m) : ℕ) : ℝ) ≤
      (m : ℝ) ^ 2 * (n : ℝ) ^ 2 * (P.ev u v - N.ev u v) := by
  have h := N2.neg_le ((P.shU i n).shU j m) ((N.shU i n).shU j m)
    (sub_nonneg.mpr B.u0) (by linarith [B.u1]) (sub_nonneg.mpr B.v0) (by linarith [B.v1])
  rw [N2.shU_ev, N2.shU_ev, N2.shU_ev, N2.shU_ev] at h
  linarith

theorem box4 {i n j m : ℕ} {u v : ℝ} (B : InB i n j m u v) (P N : N4) :
    (((P.shU i n).shU j m).c00 : ℝ) - ((((P.shU i n).shU j m).neg ((N.shU i n).shU j m) : ℕ) : ℝ) ≤
      (m : ℝ) ^ 4 * (n : ℝ) ^ 4 * (P.ev u v - N.ev u v) := by
  have h := N4.neg_le ((P.shU i n).shU j m) ((N.shU i n).shU j m)
    (sub_nonneg.mpr B.u0) (by linarith [B.u1]) (sub_nonneg.mpr B.v0) (by linarith [B.v1])
  rw [N4.shU_ev, N4.shU_ev, N4.shU_ev, N4.shU_ev] at h
  linarith

theorem ge2_sound {i n j m : ℕ} {u v : ℝ} (B : InB i n j m u v) {P : N2 × N2}
    (h : ge2 i n j m P = true) : 0 ≤ P.1.ev u v - P.2.ev u v := by
  have h1 := Nat.le_of_ble_eq_true h
  have h2 : ((((P.1.shU i n).shU j m).neg ((P.2.shU i n).shU j m) : ℕ) : ℝ) ≤
    ((P.1.shU i n).shU j m).c00 := by exact_mod_cast h1
  have hn : (0 : ℝ) < n := by exact_mod_cast B.n0
  have hm : (0 : ℝ) < m := by exact_mod_cast B.m0
  have h3 := box2 B P.1 P.2
  exact nonneg_of_mul_nonneg_right (sub_nonneg.mpr h2 |>.trans h3) (by positivity)

theorem gt2_sound {i n j m : ℕ} {u v : ℝ} (B : InB i n j m u v) {P : N2 × N2}
    (h : gt2 i n j m P = true) : 0 < P.1.ev u v - P.2.ev u v := by
  have h1 := Nat.le_of_ble_eq_true h
  have h2 : ((((P.1.shU i n).shU j m).neg ((P.2.shU i n).shU j m) : ℕ) : ℝ) <
    ((P.1.shU i n).shU j m).c00 := by exact_mod_cast h1
  have hn : (0 : ℝ) < n := by exact_mod_cast B.n0
  have hm : (0 : ℝ) < m := by exact_mod_cast B.m0
  exact (mul_pos_iff_of_pos_left (by positivity)).mp (lt_of_lt_of_le (by linarith) (box2 B P.1 P.2))

theorem gt4_sound {i n j m : ℕ} {u v : ℝ} (B : InB i n j m u v) {P : N4 × N4}
    (h : gt4 i n j m P = true) : 0 < P.1.ev u v - P.2.ev u v := by
  have h1 := Nat.le_of_ble_eq_true h
  have h2 : ((((P.1.shU i n).shU j m).neg ((P.2.shU i n).shU j m) : ℕ) : ℝ) <
    ((P.1.shU i n).shU j m).c00 := by exact_mod_cast h1
  have hn : (0 : ℝ) < n := by exact_mod_cast B.n0
  have hm : (0 : ℝ) < m := by exact_mod_cast B.m0
  exact (mul_pos_iff_of_pos_left (by positivity)).mp (lt_of_lt_of_le (by linarith) (box4 B P.1 P.2))

/-- Subdivision of the unit square: `c` cut away, `o i` settled by option `i`. -/
inductive Tr
  | c
  | o (i : ℕ)
  | u (l r : Tr)
  | v (l r : Tr)

def Tr.run (cut : ℕ → ℕ → ℕ → ℕ → Bool) (leaf : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    Tr → ℕ → ℕ → ℕ → ℕ → Bool
  | .c, i, n, j, m => cut i n j m
  | .o k, i, n, j, m => leaf k i n j m
  | .u l r, i, n, j, m => l.run cut leaf (Nat.mul 2 i) (Nat.mul 2 n) j m &&
      r.run cut leaf (Nat.succ (Nat.mul 2 i)) (Nat.mul 2 n) j m
  | .v l r, i, n, j, m => l.run cut leaf i n (Nat.mul 2 j) (Nat.mul 2 m) &&
      r.run cut leaf i n (Nat.succ (Nat.mul 2 j)) (Nat.mul 2 m)

theorem Tr.run_sound {cut : ℕ → ℕ → ℕ → ℕ → Bool} {leaf : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {u v : ℝ} :
    ∀ (T : Tr) (i n j m : ℕ), T.run cut leaf i n j m = true → InB i n j m u v →
      ∃ i n j m, InB i n j m u v ∧ (cut i n j m = true ∨ ∃ k, leaf k i n j m = true) := by
  intro T
  induction T with
  | c => exact fun i n j m h B => ⟨i, n, j, m, B, Or.inl h⟩
  | o k => exact fun i n j m h B => ⟨i, n, j, m, B, Or.inr ⟨k, h⟩⟩
  | u l r hl hr =>
    intro i n j m h B
    simp only [Tr.run, Bool.and_eq_true] at h
    have hn : 0 < Nat.mul 2 n := Nat.mul_pos two_pos B.n0
    rcases le_total ((n : ℝ) * u) (i + 1 / 2) with q | q
    · refine hl _ _ _ _ h.1 ⟨hn, B.m0, ?_, ?_, B.v0, B.v1⟩ <;>
        simp only [Nat.mul_eq] <;> push_cast <;> linarith [B.u0]
    · refine hr _ _ _ _ h.2 ⟨hn, B.m0, ?_, ?_, B.v0, B.v1⟩ <;>
        simp only [Nat.mul_eq, Nat.succ_eq_add_one] <;> push_cast <;> linarith [B.u1]
  | v l r hl hr =>
    intro i n j m h B
    simp only [Tr.run, Bool.and_eq_true] at h
    have hn : 0 < Nat.mul 2 m := Nat.mul_pos two_pos B.m0
    rcases le_total ((m : ℝ) * v) (j + 1 / 2) with q | q
    · refine hl _ _ _ _ h.1 ⟨B.n0, hn, B.u0, B.u1, ?_, ?_⟩ <;>
        simp only [Nat.mul_eq] <;> push_cast <;> linarith [B.v0]
    · refine hr _ _ _ _ h.2 ⟨B.n0, hn, B.u0, B.u1, ?_, ?_⟩ <;>
        simp only [Nat.mul_eq, Nat.succ_eq_add_one] <;> push_cast <;> linarith [B.v1]

/-! The sign leaf. -/

/-- Cell with integer corners over `10^6`. -/
structure IC where
  (e0 e1 h0 h1 G0 G1 w0 w1 : ℤ)

def IC.cell (I : IC) : Cell :=
  ⟨val I.e0, val I.e1, val I.h0, val I.h1, val I.G0, val I.G1, val I.w0, val I.w1⟩

/-- Constants of a version-3 sign leaf, over `10^6` (`aU` over `10^12`). -/
structure SP where
  (Yb X s r0 M0 M1 aU pl q z al be p mu th : ℤ)
  /-- tangent constants of the outer cover, `W` bound, first splitting value -/
  (k1 k2 wp s1 : ℤ)

/-- Ways to bound `highT`: `ph` is the scale `f`; `eb` picks `e(J) ≤ u` or `e(J) ≤ r0 B / 2`. -/
inductive Opt
  | base (ph : ℤ)
  | one (ph : ℤ) (eb : Bool)
  | pp (ph : ℤ) (eb : Bool) (j : ℕ) (dl : ℤ)
  | un (ph : ℤ) (eb : Bool)
  | uq (ph : ℤ) (eb : Bool) (s2 : ℤ) (j : ℕ) (dl : ℤ)

namespace SP

variable (I : IC) (S : SP)

/-- `x, Y, B, n = x - Y, l = s - n` over `10^6`. -/
def xL : Z1 := ⟨0, S.X, 0⟩
def BL : Z1 := ⟨500000, -S.X, S.Yb⟩
def nL : Z1 := ⟨0, S.X, -S.Yb⟩
def lL : Z1 := ⟨S.s, -S.X, S.Yb⟩
/-- `m = x + f B` over `10^12`. -/
def mL (ph : ℤ) : Z1 := ⟨500000 * ph, S.X * (1000000 - ph), S.Yb * ph⟩

/-- upper bound of `u` over `10^12`. -/
def u1 : ℤ := I.w1 * 1000000 + (I.h1 - 500000 - I.e0) * 500000 - I.G0 * 1000000

/-- `e(J)` bound over `10^18`. -/
def eL (eb : Bool) : Z1 := if eb then S.BL.smul (S.r0 * 500000) else ⟨u1 I * 1000000, 0, 0⟩

/-- `l (B - l)` over `10^18`. -/
def lm : Z1 := S.lL.smul ((500000 - S.s) * 1000000)

/-- `d (B - c)` over `10^18`. -/
def dd (d c : ℤ) : Z1 := (S.BL.addc (-c)).smul (d * 1000000)

/-- The endpoint bounds for the saving, over `10^18`. -/
def pieces (eb : Bool) : List Z2 :=
  let u := u1 I * 1000000
  let out (a : ℤ) : Z2 :=
    (((S.dd a a).addc (-u)).up.add ((S.nL.addc a).smul (S.k1 * 1000000)).up).sub
      (((S.nL.addc a).mul (S.nL.addc a)).smul S.k2)
  let a0 := I.h0 - 500000
  let a1 := I.h1 - 500000
  [(S.lm.addc (-u)).up.add ((S.nL.addc a0).smul (S.k1 * 1000000 - S.k2 * S.s)).up,
    out a0, out a1, (S.dd a0 (a0 + S.wp)).up, (S.dd a1 (a1 + S.wp)).up,
    (S.dd S.s1 (S.s1 + S.wp)).up, (S.dd S.s1 S.s1).up.sub (S.eL I eb).up]

/-- Side conditions of the `pp` option. -/
def ppSide : Bool :=
  let C := I.cell
  decide (0 < S.s) && decide (I.h1 - 500000 ≤ S.s1) && decide (0 ≤ S.k1) && decide (0 ≤ S.k2) &&
  decide (S.k2 * S.s ≤ S.k1 * 1000000) &&
  decide (val S.k1 ^ 2 ≤ 4 * val S.k2 * (cQ - C.e1 / 2 - C.G1)) &&
  decide (C.w1 ≤ cQ) && decide (1 / 2 - (cQ - C.w1) / (C.h1 - 1 / 2) ≤ val S.wp)

/-- `m²` over `10^24`. -/
def mm (ph : ℤ) : Z2 := (S.mL ph).mul (S.mL ph)

/-- `m²/4 - f x (B - d) - f² e` over `10^30`; `bd = B - d` over `10^6`, `e` over `10^18`. -/
def unS (ph : ℤ) (bd e : Z1) : Z2 :=
  (((S.mm ph).smul 250000).sub ((S.xL.mul bd).smul (ph * 1000000000000))).sub
    (e.smul (ph ^ 2)).up

/-- `(e0/2 - F) B` over `12996 · 10^18`. -/
def deB : Z1 := S.BL.smul (12996 * I.e0 * 500000 - 151 * 1000000000000)

/-- `(ph, side condition, forms that must be ≥ 0, saving over 10^30)`. -/
structure OD where
  ph : ℤ
  side : Bool
  cs : List Z2
  sv : Z2

def comp : Opt → OD
  | .base ph => ⟨ph, true, [], ⟨0, 0, 0, 0, 0, 0⟩⟩
  | .one ph eb =>
      let q := S.lm.up.sub (S.eL I eb).up
      ⟨ph, true, [q], q.smul (ph ^ 2)⟩
  | .pp ph eb j dl =>
      let ps := S.pieces I eb
      let q := (ps.getD j ⟨0, 0, 0, 0, 0, 0⟩).addc (-(dl * 1000000000000))
      ⟨ph, S.ppSide I, q :: ps.map fun r => r.sub q, q.smul (ph ^ 2)⟩
  | .un ph eb =>
      let b2 := (S.lL.smul (-2))
      ⟨ph, true,
        [((S.BL.smul ph).up.add (b2.smul ph).up).sub (S.xL.smul 1000000).up,
          S.BL.up.add b2.up,
          ((deB I S).up.add (S.lm.smul 12996).up).sub ((S.eL I eb).smul 12996).up],
        S.unS ph ⟨500000 - S.s, 0, 0⟩ (S.eL I eb)⟩
  | .uq ph eb s2 j dl =>
      let bd := S.BL.addc (-s2)
      let ps := [S.unS ph ⟨500000 - S.s, 0, 0⟩ (S.lL.smul 500000000000), S.unS ph bd (S.eL I eb),
        S.unS ph bd ⟨s2 * 500000000000, 0, 0⟩]
      let q := (ps.getD j ⟨0, 0, 0, 0, 0, 0⟩).addc (-(dl * 1000000000000000000000000))
      ⟨ph, decide (0 ≤ s2),
        [((S.BL.addc (-(2 * s2))).smul ph).up.sub (S.xL.smul 1000000).up,
          (S.BL.addc (-(2 * s2))).up,
          ((deB I S).up.add ((S.dd s2 s2).smul 12996).up).sub ((S.eL I eb).smul 12996).up,
          (deB I S).up.add (((S.dd s2 s2).addc (-(s2 * 500000000000))).smul 12996).up] ++
          ps.map fun r => r.sub q, q⟩

/-- Everything of an option that the boxes need: forms `≥ 0`, the gap, eight quartics. -/
structure Ready where
  cs : List (N2 × N2)
  gap : N2 × N2
  psi : List (N4 × N4)

def _root_.DHK4.Shoulder.Z2.pn (P : Z2) : N2 × N2 := (P.pos, P.neg)
def _root_.DHK4.Shoulder.Z4.pn (P : Z4) : N4 × N4 := (P.pos, P.neg)

/-- `1 + p Y (2 n + J)` over `10^18`. -/
def cz : Z2 :=
  ⟨1000000000000000000, 0, S.p * S.Yb * (I.h1 - 500000 - S.s), 0, 2 * S.p * S.Yb * S.X,
    -(2 * S.p * S.Yb ^ 2)⟩

/-- First test form at a corner, over `10^24`. -/
def aZ (e t G : ℤ) : Z2 :=
  let cw := 2 * S.al * 1000000 + S.mu * (I.h0 - 500000 + S.s) - 2 * S.th * S.pl
  let w := if 0 ≤ cw then I.w0 else I.w1
  let R := (e + G) * 500000000000 - (1000000 - t) * (e * 500000 - 2904739919) -
    (500000 - t) * G * 1000000 - S.pl * (S.aU - (e + G) * 1000000) - S.q * G * 1000000 +
    2 * S.z * G * 1000000 - S.z ^ 2 * (1000000 - t)
  ⟨cw * w * 1000000 + S.be * (e + G) * 1000000000000 + S.th * R,
    -((S.al * t * 1000000 + S.mu * S.aU) * S.X), -(S.be * t * S.Yb * 1000000),
    -(S.mu * t * S.X ^ 2), (1000000 + S.mu - S.th) * t * (S.X * S.Yb), S.th * t * S.Yb ^ 2⟩

def corn : List (ℤ × ℤ × ℤ) :=
  let t0 := 1000000 - I.h1
  let t1 := 1000000 - I.h0
  [(I.e0, t0, I.G0), (I.e0, t0, I.G1), (I.e0, t1, I.G0), (I.e0, t1, I.G1),
    (I.e1, t0, I.G0), (I.e1, t0, I.G1), (I.e1, t1, I.G0), (I.e1, t1, I.G1)]

/-- Rounded first form, over `10^12`. -/
def a12 (c : ℤ × ℤ × ℤ) : Z2 := (S.aZ I c.1 c.2.1 c.2.2).fdiv 1000000000000

/-- `gap` over `12996 · 10^30`. -/
def gapZ (o : OD) : Z2 :=
  (((S.mm o.ph).smul 151000000).add (o.sv.smul 12996)).sub
    ((((S.mL o.ph).smul (-2)).addc 1000000000000).smul
      ((12996 * I.e1 * 500000 - 151 * 1000000000000) * 1000000)).up

/-- Upper bound for `-F (1 - m)² - saving`, over `10^12`. -/
def t0Z (o : OD) : Z2 :=
  let r := ((S.mL o.ph).smul (-1)).addc 1000000000000
  ((((r.mul r).smul 151000000).add (o.sv.smul 12996)).fdiv 12996000000000000000000).smul (-1)

def ready (o : OD) : Ready :=
  let t0 := S.t0Z o
  let cz := S.cz I
  ⟨(((S.mL o.ph).smul (-1)).addc 500000000000).up.pn :: o.cs.map Z2.pn, (S.gapZ I o).pn,
    (corn I).map fun c =>
      (Z4.comb 1000000000000000000000000 (S.a12 I c) c.2.1 cz
        (t0.addc (c.1 * 500000 + o.ph * c.2.2))).pn⟩

end SP

def SP.Ready.ok (r : SP.Ready) (i n j m : ℕ) : Bool :=
  r.cs.all (ge2 i n j m) && gt2 i n j m r.gap && r.psi.all (gt4 i n j m)

namespace SP

variable (I : IC) (S : SP)

/-- `Y ≤ x + a1 - M` as a form that is `≤ 0`, over `10^6`. -/
def cutL (M : ℤ) : Z2 := ⟨-(I.h1 - 500000 - M), -S.X, S.Yb, 0, 0, 0⟩

/-- The quadratic cut as a form that is `≤ 0`, over `10^12`. -/
def cutZ : Z2 :=
  ⟨-(S.aU + (2 * I.w1 - I.e0 - I.G0) * 1000000 - (1000000 - I.h1) * S.M0), (S.s - S.M0) * S.X, 0,
    -(S.X ^ 2), S.X * S.Yb, 0⟩

/-- Restriction of a form to `x = 0`. -/
def _root_.DHK4.Shoulder.Z2.at0 (P : Z2) : Z2 := ⟨P.c00, 0, P.c01, 0, 0, P.c02⟩

def polyOK (opts : List Opt) (T0 T : Tr) : Bool :=
  let As := (corn I).map fun c => (S.a12 I c).pn
  let A0 := (corn I).map fun c => (Z2.at0 (S.a12 I c)).pn
  let c0 := (Z2.at0 (S.cutL I S.M0)).pn
  let c1 := (S.cutL I S.M1).pn
  let c2 := (S.cutZ I).pn
  let rs := opts.map fun o => S.ready I (S.comp I o)
  opts.all (fun o => (S.comp I o).side && decide (0 ≤ (S.comp I o).ph) &&
    decide ((S.comp I o).ph ≤ 1000000)) &&
  T0.run (fun i n j m => gt2 i n j m c0) (fun _ i n j m => A0.all (gt2 i n j m)) 0 1 0 1 &&
  T.run (fun i n j m => gt2 i n j m c1 || gt2 i n j m c2)
    (fun k i n j m => match rs[k]? with
      | some r => As.all (gt2 i n j m) && r.ok i n j m
      | none => false) 0 1 0 1

/-- Scalar conditions linking the integers to the cell. -/
def scalOK : Bool :=
  let C := I.cell
  decide (0 < S.pl) && decide (0 < S.Yb) && decide (0 < S.X) && decide (0 ≤ S.p) &&
  decide (0 ≤ S.mu) && decide (0 ≤ S.th) &&
  decide (1 - C.h0 - C.cx / val S.Yb ≤ val S.X) &&
  decide (1 - C.h0 ≤ val S.q) && decide (C.e1 / 2 + C.G1 + FQ / 4 ≤ val S.q * val S.pl) &&
  decide (C.atU * 1000000000000 ≤ S.aU) &&
  (decide (S.M1 ≤ S.M0) || decide (S.M1 ≤ S.s - S.X))

end SP

/-! The leaf for small `w` (paper, section 9) and the certificate. -/

/-- `ls` are lower bounds for the gap mass in the low neighbourhood of a vertex with small gap. -/
def zrun (C : Cell) (k p : ℚ) : ℚ → List ℤ → Bool
  | l, ls =>
    let sp := 2 * (C.e1 + C.G1 - l) - FQ - k + (2 * C.e1 - FQ) * p
    let R := FQ / 4 + 2 * k * ((1 - C.h1) - 1 / 4) - k ^ 2 - C.w1
    decide (0 < sp) && decide (R ≤ sp * p) &&
    match ls with
    | [] => decide (sp * C.G1 + 2 * k * C.D1 < C.h0 * R)
    | n :: ls => decide (val n * sp ≤ R * (C.h0 - 1 / 2 - p) - 2 * k * C.D1) && zrun C k p (val n) ls

def zOK (C : Cell) (Yb : ℤ) (k p : ℚ) (ls : List ℤ) : Bool :=
  let R := FQ / 4 + 2 * k * ((1 - C.h1) - 1 / 4) - k ^ 2 - C.w1
  C.rootOK (val Yb) && decide (0 < k) && decide (0 < p) && decide (p < 1 / 2) && decide (0 < R) &&
  decide (R * val Yb ≤ 2 * k * (C.e0 / 2 + FQ / 4)) && zrun C k p 0 ls

inductive Cert3
  | se (m : ℤ) (l r : Cert3)
  | sh (m : ℤ) (l r : Cert3)
  | sG (m : ℤ) (l r : Cert3)
  | sw (m : ℤ) (l r : Cert3)
  | old (c : Cert2)
  | m3 (kind : ℕ) (s i : ℤ) (f : Flo)
  | dz (Yb k p : ℤ) (ls : List ℤ)
  | sg (kind : ℕ) (i : ℤ) (f : Flo) (ps : List ℤ) (S : SP) (opts : List Opt) (T0 T : Tr)

def check3 : Cert3 → IC → Bool
  | .se m l r, I => check3 l { I with e1 := m } && check3 r { I with e0 := m }
  | .sh m l r, I => check3 l { I with h1 := m } && check3 r { I with h0 := m }
  | .sG m l r, I => check3 l { I with G1 := m } && check3 r { I with G0 := m }
  | .sw m l r, I => check3 l { I with w1 := m } && check3 r { I with w0 := m }
  | .old c, I => check2 c I.cell
  | .m3 kd s i f, I => I.cell.good && I.cell.sOK2 (val s) (val i) kd && floOK3 I.cell (val s) f &&
      decide (I.cell.D1 < (1 - I.cell.h1) * val f.M0)
  | .dz Yb k p ls, I => zOK I.cell Yb (val k) (val p) ls
  | .sg kd i f ps S opts T0 T, I =>
      I.cell.rootOK (val S.Yb) && I.cell.sOK2 (val S.s) (val i) kd && floOK3 I.cell (val S.s) f &&
      decide (f.r0 = S.r0) && decide (f.M0 = S.M0) &&
      decide (I.cell.chain (I.cell.kap (val S.Yb)) 0 ps = val S.pl) && S.scalOK I &&
      S.polyOK I opts T0 T

end DHK4.Shoulder
