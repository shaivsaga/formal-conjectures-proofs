module

public import DenseHalfK4Free.Core

/-!
# COVER checker, definitions

One chart: `h = lam`, `ε`, `Q = C - G`, `W = 1/2 + (w - c)/a`. Then `w = c + a(W - 1/2)`, `u = aW + Q`,
`D = C + Q + a(2W - h)` with `a = h - 1/2`, `C = c - ε/2`. All tests are on `ℚ`.
Soundness is in `CovCell.lean`, `CovLeaf.lean` and `CovSound.lean`.
-/

@[expose] public section

namespace DHK4.Cover.Cov
open DenseHalfK4Free

def FQ : ℚ := 4 * cExt - 1 / 4

/-- A cell. `g` is the proved lower bound for `G` on the whole window. -/
structure Cell where
  l : ℚ
  h : ℚ
  e : ℚ
  E : ℚ
  v : ℚ
  V : ℚ
  w : ℚ
  W : ℚ
  g : ℚ

namespace Cell
variable (c : Cell)
/-- `C ≥ cm`, `C ≤ cp`. -/
def cm : ℚ := cExt - c.E / 2
def cp : ℚ := cExt - c.e / 2
/-- `W ≥ 4hC + 2Q` improves the lower end of `W`. -/
def w' : ℚ := max c.w (4 * c.l * c.cm + 2 * c.v)
def wlo : ℚ := cExt + min ((c.l - 1 / 2) * (c.w' - 1 / 2)) ((c.h - 1 / 2) * (c.w' - 1 / 2))
def U : ℚ := (c.h - 1 / 2) * c.W + c.V
def ulo : ℚ := min ((c.l - 1 / 2) * c.w') ((c.h - 1 / 2) * c.w') + c.v
def D : ℚ := c.cp + c.V +
  if 4 * c.h ≤ 4 * c.W + 1 then (c.h - 1 / 2) * (2 * c.W - c.h)
  else max ((c.l - 1 / 2) * (2 * c.W - c.l)) ((c.h - 1 / 2) * (2 * c.W - c.l))
def Glo : ℚ := max c.g (c.cm - c.V)
def Ghi : ℚ := c.cp - c.v
/-- Conditions kept by all splits. -/
def ok : Bool := decide (1 / 2 < c.l ∧ c.h < 1 ∧ 2 * FQ < c.e ∧ c.E < 2 * cExt ∧ 0 ≤ c.W ∧ 0 ≤ c.g)
end Cell

/-- Justified lower bounds `j` for `t - x` at high vertices. -/
inductive J where
  | a (j : ℚ)
  | b (j : ℚ)

def J.val : J → ℚ
  | .a j => j
  | .b j => j

def J.ok (c : Cell) : J → Bool
  | .a j => decide (0 < j ∧ j ^ 2 ≤ c.e / 2 + FQ / 4 ∧
      1 / 2 - c.Glo / c.h < j + (c.e / 2 + FQ / 4) / j)
  | .b j => decide (0 < j ∧ j ≤ 1 / 3 ∧ j / 2 - 3 * j ^ 2 / 4 + c.U < cExt)

/-- The walk test: `τ ≤ k` and `b_H ≤ b` are impossible together. -/
def walkT (c : Cell) (j k b : ℚ) : Bool :=
  let L := c.l - k
  let m := 1 / 2 - j
  let mu := c.D / L
  let J0 := min (2 * c.l ^ 2 / 9) (m * (c.l - m))
  let P0 := (1 - mu) * min ((c.l / 3 - k) * (2 * c.l / 3)) ((m - k) * (c.l - m)) / (4 * (c.h - k))
  let A := b * (2 * c.D - b) / (2 * J0)
  let eta := (max 0 (c.D - P0)) ^ 2 / J0
  let z := FQ / 2 - eta
  let B := max 0 (mu * (1 - mu) / 4 - A + eta)
  let d := L - 1 / 4
  let x := c.wlo + c.E / 2 - FQ + mu ^ 2 / 4 + B + z - 8 * (c.wlo - A) ^ 2 / (1 - c.l) ^ 2
  decide (0 < k ∧ k < c.l / 3 ∧ c.l / 3 ≤ m ∧ m < c.l ∧ 33 / 100 ≤ L ∧ 0 ≤ b ∧ b ≤ c.D ∧ c.U < cExt ∧
    mu < 1 / 2 ∧ 0 < z ∧ A < cExt ∧ (1 - c.l) ^ 2 ≤ 16 * (c.wlo - A) ∧
    (L < 1 / 2 → FQ / 2 + c.D ≤ d / 2 ∧ (max 0 (c.U / (2 * k) - d)) ^ 2 < d ^ 2 + FQ / 4 - A) ∧
    (x < 0 ∨ x ^ 2 < z * (z + 2 * B)))

/-- Justified floors `τ ≥ a + s`. -/
inductive F0 where
  | triv
  | q
  | u
  | d
  | w (j : J) (k : ℚ)

def F0.ok (c : Cell) (s : ℚ) : F0 → Bool
  | .triv => decide (s ≤ 1 / 2 - c.h)
  | .q => decide ((0 < s ∧ s * c.W ≤ c.v) ∨ (s ≤ 0 ∧ s * (2 * c.cm) ≤ c.v))
  | .u => decide (s ≤ (c.l - 1 / 2) * (2 * c.w' - 1) + 2 * c.v ∧ s ≤ (c.h - 1 / 2) * (2 * c.w' - 1) + 2 * c.v)
  | .d => decide (s ≤ 1 / 2 - c.W - c.cp / (c.l - 1 / 2))
  | .w j k => j.ok c && walkT c j.val k c.D && decide (s ≤ k - (c.h - 1 / 2))

/-- The rounded test at a floor `k`, when `b_H ≥ b`. -/
def roundT (c : Cell) (k b : ℚ) : Bool :=
  let B := (c.D - b) / k + b * min (3 / c.l) (1 / k)
  let R := c.U / c.l ^ 2
  let A := c.h - 1 / 2
  let a := c.l - 1 / 2
  let X := fun n : ℚ => (A + n) * (1 / 2 - (A + n)) + (A - a) * max 0 (2 * (A + n) - 1 / 2) + (A + n) ^ 2 * R +
    (B - n) ^ 2 + max 0 (B - 2 * n - a) * c.D / c.l
  decide (0 < k ∧ 0 ≤ b ∧ c.U < cExt ∧ B ≤ 183 / 1000 ∧ 0 < 1 / 2 - 4 * B / 3 - R - k / (4 * c.h) ∧
    B / 2 - 2 * B ^ 2 / 3 + (1 / 2 - B) ^ 2 * R - (1 / 2 - B) * B * k / (2 * c.h) < cExt ∧
    X 0 < cExt ∧ X B < cExt)

/-- The low edge test: the two `δ` values on a low edge sum to at least `r`. -/
def lowT (c : Cell) (r : ℚ) : Bool :=
  let R := c.U / c.l ^ 2
  let Y := c.h - 1 / 2 + r
  decide (0 < r ∧ r < 1 / 3 ∧ R < 1 / 2 - 3 * r / 2 ∧ r / 2 - 3 * r ^ 2 / 4 + R * (1 / 2 - r) ^ 2 < cExt ∧
    (1 < 16 * (1 - R) * cExt ∨ (4 * (1 - R) * Y ≤ 1 ∧ Y / 2 - (1 - R) * Y ^ 2 < cExt)))

/-- Slabs of `h0_region`: `lam` range, `D` and `u` bounds, in units `10⁻⁵`. -/
abbrev Slab := Nat × Nat × Nat × Nat

/-- Scalar leaves. -/
inductive Leaf where
  | G
  | z
  | uneg
  | dneg
  | turan
  | excess
  | cap
  | xw (j : J)
  | core (s : Slab)
  | sum (j : J) (f : F0) (s : ℚ)
  | edge (r : ℚ)
  | price (f : F0) (s r : ℚ)
  | round (f : F0) (s : ℚ)
  | clip (j : J) (f : F0) (s k b : ℚ)
  | walkround (j : J) (k : ℚ)

/-- The slab table is an argument, so this file does not depend on the stability proof. -/
def leafOK (T : List Slab) (c : Cell) : Leaf → Bool
  | .G => decide (c.Ghi < c.g)
  | .z => decide (c.W < 4 * c.l * c.cm + 2 * c.v ∧ 0 ≤ c.cm)
  | .uneg => decide (c.U < 0)
  | .dneg => decide (c.D < 0)
  | .turan => decide ((1 - c.l) ^ 2 / 3 < c.wlo ∧ 0 ≤ c.cm)
  | .excess => decide ((1 - c.l) / 2 < c.e + c.Glo)
  | .cap => decide (0 ≤ 1 / 2 - c.Glo / c.h → (1 / 2 - c.Glo / c.h) ^ 2 < 4 * (c.e / 2 + FQ / 4))
  | .xw j => j.ok c && decide ((1 - c.l - j.val) * (1 - c.l) < 2 * c.wlo ∧ 0 ≤ c.cm)
  | .core s => T.contains s && decide ((s.1 : ℚ) / 100000 ≤ c.l ∧ c.h ≤ (s.2.1 : ℚ) / 100000 ∧
      c.D ≤ (s.2.2.1 : ℚ) / 100000 ∧ c.U ≤ (s.2.2.2 : ℚ) / 100000)
  | .sum j f s => j.ok c && f.ok c s && decide (0 ≤ c.cm ∧ 0 < c.l - 1 / 2 + s ∧
      (1 - c.l - j.val) * c.D < (c.l - 1 / 2 + s) * c.wlo)
  | .edge r => lowT c r && decide (c.U < cExt ∧
      (2 * (c.l - 1 / 2) + r) * c.D < r * (c.l * (c.l - 1 / 2) - c.cp + c.v))
  | .price f s r => lowT c r && f.ok c s && decide (0 ≤ c.cm ∧ 0 < c.l - 1 / 2 + s ∧ c.U < cExt ∧
      3 * (c.h - 1 / 2 + r) ≤ 2 * (1 - c.h) ∧
      c.W - 3 * (c.l - 1 / 2) / 4 < r / 2 * min 1 ((c.l - 1 / 2 + s) / (c.l - 1 / 2)))
  | .round f s => f.ok c s && decide (0 ≤ c.cm) && roundT c (c.l - 1 / 2 + s) 0
  | .clip j f s k b => j.ok c && f.ok c s && decide (0 ≤ c.cm) && walkT c j.val k b && roundT c k 0 &&
      roundT c (c.l - 1 / 2 + s) b
  | .walkround j k => j.ok c && decide (0 ≤ c.cm) && walkT c j.val k c.D && roundT c k 0

end DHK4.Cover.Cov
