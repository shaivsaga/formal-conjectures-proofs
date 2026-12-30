module

public import DHK4.Shoulder.PolyPos

/-! Polynomials with natural coefficients on boxes. A signed polynomial is a difference `P - N`;
the kernel only sees `Nat` operations. Generated text, see `box_gen` in the seat folder. -/

@[expose] public section

namespace DHK4.Shoulder

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul

theorem coef_le (p n : ℕ) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    -((n - p : ℕ) : ℝ) ≤ p * z - n * z := by
  rcases le_total n p with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, neg_zero, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) h0
  · rw [Nat.cast_sub h]
    have : (p : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

/-- Natural coefficients; `cab` belongs to `u^a v^b`, total degree at most 2. -/
@[ext] structure N2 where
  (c00 c10 c01 c20 c11 c02 : ℕ)

namespace N2

def ev (P : N2) (u v : ℝ) : ℝ :=
  P.c00 + P.c10 * u + P.c01 * v + P.c20 * u ^ 2 + P.c11 * (u * v) + P.c02 * v ^ 2

/-- `n^2 P((i + u') / n, v)` with the variables exchanged. -/
def shU (P : N2) (i n : ℕ) : N2 :=
  let n2 := n *ₙ n
  let i2 := i *ₙ i
  { c00 := n2 *ₙ P.c00 +ₙ i *ₙ n *ₙ P.c10 +ₙ i2 *ₙ P.c20,
    c10 := n2 *ₙ P.c01 +ₙ i *ₙ n *ₙ P.c11,
    c01 := n *ₙ P.c10 +ₙ 2 *ₙ i *ₙ P.c20,
    c20 := n2 *ₙ P.c02,
    c11 := n *ₙ P.c11,
    c02 := P.c20 }

theorem shU_ev (P : N2) (i n : ℕ) (u v : ℝ) :
    (P.shU i n).ev v (n * u - i) = (n : ℝ) ^ 2 * P.ev u v := by
  simp only [shU, ev, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- Sum of the coefficients where `N` exceeds `P`, plus the constant of `N`. -/
def neg (P N : N2) : ℕ :=
  N.c00 +ₙ (N.c10 -ₙ P.c10) +ₙ (N.c01 -ₙ P.c01) +ₙ (N.c20 -ₙ P.c20) +ₙ (N.c11 -ₙ P.c11)
    +ₙ (N.c02 -ₙ P.c02)

theorem neg_le (P N : N2) {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    (P.c00 : ℝ) - (P.neg N : ℕ) ≤ P.ev u v - N.ev u v := by
  unfold neg ev
  simp only [Nat.add_eq, Nat.sub_eq]
  push_cast
  have h10 := coef_le P.c10 N.c10 hu hu1
  have h01 := coef_le P.c01 N.c01 hv hv1
  have h20 := coef_le P.c20 N.c20 (pow_nonneg hu 2) (pow_le_one₀ (n := 2) hu hu1)
  have h11 := coef_le P.c11 N.c11 (mul_nonneg hu hv) (mul_le_one_aux hu1 hv hv1)
  have h02 := coef_le P.c02 N.c02 (pow_nonneg hv 2) (pow_le_one₀ (n := 2) hv hv1)
  linarith

end N2

/-- Natural coefficients; `cab` belongs to `u^a v^b`, total degree at most 4. -/
@[ext] structure N4 where
  (c00 c10 c01 c20 c11 c02 c30 c21 c12 c03 c40 c31 c22 c13 c04 : ℕ)

namespace N4

def ev (P : N4) (u v : ℝ) : ℝ :=
  P.c00 + P.c10 * u + P.c01 * v + P.c20 * u ^ 2 + P.c11 * (u * v) + P.c02 * v ^ 2 + P.c30 * u ^ 3
    + P.c21 * (u ^ 2 * v) + P.c12 * (u * v ^ 2) + P.c03 * v ^ 3 + P.c40 * u ^ 4 + P.c31 * (u ^ 3 * v)
    + P.c22 * (u ^ 2 * v ^ 2) + P.c13 * (u * v ^ 3) + P.c04 * v ^ 4

/-- `n^4 P((i + u') / n, v)` with the variables exchanged. -/
def shU (P : N4) (i n : ℕ) : N4 :=
  let n2 := n *ₙ n
  let n3 := n2 *ₙ n
  let n4 := n2 *ₙ n2
  let i2 := i *ₙ i
  let i3 := i2 *ₙ i
  let i4 := i2 *ₙ i2
  { c00 := n4 *ₙ P.c00 +ₙ i *ₙ n3 *ₙ P.c10 +ₙ i2 *ₙ n2 *ₙ P.c20 +ₙ i3 *ₙ n *ₙ P.c30 +ₙ i4 *ₙ P.c40,
    c10 := n4 *ₙ P.c01 +ₙ i *ₙ n3 *ₙ P.c11 +ₙ i2 *ₙ n2 *ₙ P.c21 +ₙ i3 *ₙ n *ₙ P.c31,
    c01 := n3 *ₙ P.c10 +ₙ 2 *ₙ i *ₙ n2 *ₙ P.c20 +ₙ 3 *ₙ i2 *ₙ n *ₙ P.c30 +ₙ 4 *ₙ i3 *ₙ P.c40,
    c20 := n4 *ₙ P.c02 +ₙ i *ₙ n3 *ₙ P.c12 +ₙ i2 *ₙ n2 *ₙ P.c22,
    c11 := n3 *ₙ P.c11 +ₙ 2 *ₙ i *ₙ n2 *ₙ P.c21 +ₙ 3 *ₙ i2 *ₙ n *ₙ P.c31,
    c02 := n2 *ₙ P.c20 +ₙ 3 *ₙ i *ₙ n *ₙ P.c30 +ₙ 6 *ₙ i2 *ₙ P.c40,
    c30 := n4 *ₙ P.c03 +ₙ i *ₙ n3 *ₙ P.c13,
    c21 := n3 *ₙ P.c12 +ₙ 2 *ₙ i *ₙ n2 *ₙ P.c22,
    c12 := n2 *ₙ P.c21 +ₙ 3 *ₙ i *ₙ n *ₙ P.c31,
    c03 := n *ₙ P.c30 +ₙ 4 *ₙ i *ₙ P.c40,
    c40 := n4 *ₙ P.c04,
    c31 := n3 *ₙ P.c13,
    c22 := n2 *ₙ P.c22,
    c13 := n *ₙ P.c31,
    c04 := P.c40 }

theorem shU_ev (P : N4) (i n : ℕ) (u v : ℝ) :
    (P.shU i n).ev v (n * u - i) = (n : ℝ) ^ 4 * P.ev u v := by
  simp only [shU, ev, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- Sum of the coefficients where `N` exceeds `P`, plus the constant of `N`. -/
def neg (P N : N4) : ℕ :=
  N.c00 +ₙ (N.c10 -ₙ P.c10) +ₙ (N.c01 -ₙ P.c01) +ₙ (N.c20 -ₙ P.c20) +ₙ (N.c11 -ₙ P.c11)
    +ₙ (N.c02 -ₙ P.c02) +ₙ (N.c30 -ₙ P.c30) +ₙ (N.c21 -ₙ P.c21) +ₙ (N.c12 -ₙ P.c12)
    +ₙ (N.c03 -ₙ P.c03) +ₙ (N.c40 -ₙ P.c40) +ₙ (N.c31 -ₙ P.c31) +ₙ (N.c22 -ₙ P.c22)
    +ₙ (N.c13 -ₙ P.c13) +ₙ (N.c04 -ₙ P.c04)

theorem neg_le (P N : N4) {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    (P.c00 : ℝ) - (P.neg N : ℕ) ≤ P.ev u v - N.ev u v := by
  unfold neg ev
  simp only [Nat.add_eq, Nat.sub_eq]
  push_cast
  have h10 := coef_le P.c10 N.c10 hu hu1
  have h01 := coef_le P.c01 N.c01 hv hv1
  have h20 := coef_le P.c20 N.c20 (pow_nonneg hu 2) (pow_le_one₀ (n := 2) hu hu1)
  have h11 := coef_le P.c11 N.c11 (mul_nonneg hu hv) (mul_le_one_aux hu1 hv hv1)
  have h02 := coef_le P.c02 N.c02 (pow_nonneg hv 2) (pow_le_one₀ (n := 2) hv hv1)
  have h30 := coef_le P.c30 N.c30 (pow_nonneg hu 3) (pow_le_one₀ (n := 3) hu hu1)
  have h21 := coef_le P.c21 N.c21 (mul_nonneg (pow_nonneg hu 2) hv) (mul_le_one_aux (pow_le_one₀ (n := 2) hu hu1) hv hv1)
  have h12 := coef_le P.c12 N.c12 (mul_nonneg hu (pow_nonneg hv 2)) (mul_le_one_aux hu1 (pow_nonneg hv 2) (pow_le_one₀ (n := 2) hv hv1))
  have h03 := coef_le P.c03 N.c03 (pow_nonneg hv 3) (pow_le_one₀ (n := 3) hv hv1)
  have h40 := coef_le P.c40 N.c40 (pow_nonneg hu 4) (pow_le_one₀ (n := 4) hu hu1)
  have h31 := coef_le P.c31 N.c31 (mul_nonneg (pow_nonneg hu 3) hv) (mul_le_one_aux (pow_le_one₀ (n := 3) hu hu1) hv hv1)
  have h22 := coef_le P.c22 N.c22 (mul_nonneg (pow_nonneg hu 2) (pow_nonneg hv 2)) (mul_le_one_aux (pow_le_one₀ (n := 2) hu hu1) (pow_nonneg hv 2) (pow_le_one₀ (n := 2) hv hv1))
  have h13 := coef_le P.c13 N.c13 (mul_nonneg hu (pow_nonneg hv 3)) (mul_le_one_aux hu1 (pow_nonneg hv 3) (pow_le_one₀ (n := 3) hv hv1))
  have h04 := coef_le P.c04 N.c04 (pow_nonneg hv 4) (pow_le_one₀ (n := 4) hv hv1)
  linarith

end N4

end DHK4.Shoulder
