/- No imports beyond core Lean: the data shards need no Mathlib in memory. -/
module

/-!
# Kernel checker for the cells of `high.cert` (definitions; soundness is in `HighCheck.lean`)

A cell is a rectangle in `(m, λ)` with the seven multipliers of the file. All numbers are integers: `m` has unit `2⁻⁵³`,
`λ` unit `2⁻¹⁰`, multipliers unit `2⁻²⁰`. For each side (`L`, `H`) a tree of triangles covers the domain of `(a, b)`. On a leaf,
`N (y + Θ) + Σ ν_j g_j ≤ 0` is checked, where `S` in `Θ` is replaced by a mixture (weights `μ_i`, `N = Σ μ_i`) of the *proved* caps
and `g_j ≥ 0` are the domain constraints `λ - a`, `1 - λ - b`, `a + b - 1/2`. The left side is quadratic in `(a, b)` and affine in
`(m, λ)`, so it suffices that its six Bernstein coefficients on the triangle are `≤ 0` at the four corners.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace High

/-- Homogeneous point: `(a, b) = (x / z, y / z)`. -/
structure Pt where
  x : Int
  y : Int
  z : Int

/-- `aa a² + ab a b + bb b² + az a + bz b + zz + m (xd (a + b) + xz) + λ (yb b + yz)`. -/
structure Form where
  aa : Int
  ab : Int
  bb : Int
  az : Int
  bz : Int
  zz : Int
  xd : Int
  xz : Int
  yb : Int
  yz : Int

/-- One line of `high.cert` (`y2 = 1` throughout). -/
structure Cell where
  m0 : Int
  m1 : Int
  l0 : Int
  l1 : Int
  y0 : Int
  y1 : Int
  y3 : Int
  al : Int
  be : Int
  ga : Int
  ka : Int

/-- Triangle tree. `leaf μ₁ μ₂ μ₃ ν₁ ν₂ ν₃`; `node i r s t₁ t₂` cuts edge `i` at `r P + s Q`. -/
inductive Tree where
  | leaf (u1 u2 u3 n1 n2 n3 : Nat)
  | node (i r s : Nat) (t1 t2 : Tree)

/-- `A + m X + λ Y ≤ 0` at the four corners, for (twice) the Bernstein coefficient of the pair `p, q`. -/
def pairOK (c : Cell) (f : Form) (p q : Pt) : Bool :=
  let zz := p.z * q.z
  let xx := p.x * q.z + p.z * q.x
  let yy := p.y * q.z + p.z * q.y
  let A := 9223372036854775808 * -- 2^63
    (2 * f.aa * (p.x * q.x) + f.ab * (p.x * q.y + p.y * q.x) + 2 * f.bb * (p.y * q.y)
      + f.az * xx + f.bz * yy + 2 * f.zz * zz)
  let X := 1024 * (f.xd * (xx + yy) + 2 * f.xz * zz)
  let Y := 9007199254740992 * (f.yb * yy + 2 * f.yz * zz)
  decide (A + c.m0 * X + c.l0 * Y ≤ 0) && decide (A + c.m0 * X + c.l1 * Y ≤ 0) &&
  decide (A + c.m1 * X + c.l0 * Y ≤ 0) && decide (A + c.m1 * X + c.l1 * Y ≤ 0)

def triOK (c : Cell) (f : Form) (p q r : Pt) : Bool :=
  pairOK c f p p && pairOK c f q q && pairOK c f r r &&
  pairOK c f p q && pairOK c f p r && pairOK c f q r

/-- Leaf form on `L`, scale `2²⁰ · 25992`. Caps: 1, 2, 4. -/
def formL (c : Cell) (u1 u2 u3 n1 n2 : Int) : Form where
  aa := c.be * (-25992 * (u1 + u2 + u3) - 12996 * u1 + 6498 * u2 - 302 * u3)
  ab := -(c.al + c.be) * 25992 * (u1 + u2 + u3) + c.be * (-25992 * u1 + 12996 * u2 - 604 * u3)
  bb := (-25992 * c.al + 6498 * c.ga) * (u1 + u2 + u3) + c.be * (-12996 * u1 + 6498 * u2 - 302 * u3)
  az := 27254587392 * (u1 + u2 + u3 - n1) + c.be * (25992 * u1 + 13600 * u3)
  bz := (1048576 - c.y3) * 25992 * (u1 + u2 + u3) + c.be * (25992 * u1 + 13600 * u3) - 27254587392 * n2
  zz := c.y0 * 25992 * (u1 + u2 + u3) - 6800 * c.be * u3 + 27254587392 * n2
  xd := 0
  xz := -27254587392 * (u1 + u2 + u3) + 12996 * c.be * (u2 + u3)
  yb := 0
  yz := 27254587392 * (n1 - n2)

/-- Leaf form on `H`, same scale. Caps: 1, 2, 3. -/
def formH (c : Cell) (u1 u2 u3 n1 n2 n3 : Int) : Form where
  aa := -25992 * c.be * (u1 + u2 + u3) + c.al * (-12996 * u1 + 6498 * u2)
  ab := -(c.al + c.be + c.ga) * 25992 * (u1 + u2 + u3) + c.al * (-25992 * u1 + 12996 * u2)
  bb := (-25992 * c.al - 19494 * c.ka) * (u1 + u2 + u3) + c.al * (-12996 * u1 + 6498 * u2)
  az := (1048576 + c.y3) * 25992 * (u1 + u2 + u3) + c.al * (25992 * u1 - 151 * u3) + 27254587392 * (n3 - n1)
  bz := (27254587392 + 12996 * c.ka) * (u1 + u2 + u3) + c.al * (25992 * u1 - 151 * u3) + 27254587392 * (n3 - n2)
  zz := c.y1 * 25992 * (u1 + u2 + u3) + 27254587392 * n2 - 13627293696 * n3
  xd := 25992 * c.al * u3
  xz := -27254587392 * (u1 + u2 + u3) + 12996 * c.al * u2
  yb := 12996 * (c.ga - c.ka) * (u1 + u2 + u3)
  yz := 27254587392 * (n1 - n2)

/-- `d ≥ 49/100` at a vertex. -/
def ge49 (p : Pt) : Bool := decide (49 * p.z ≤ 100 * (p.x + p.y))

def cut (r s : Nat) (p q : Pt) : Pt := ⟨r * p.x + s * q.x, r * p.y + s * q.y, r * p.z + s * q.z⟩

def checkTree (lf : Nat → Nat → Nat → Nat → Nat → Nat → Pt → Pt → Pt → Bool) : Tree → Pt → Pt → Pt → Bool
  | .leaf u1 u2 u3 n1 n2 n3, p, q, r => lf u1 u2 u3 n1 n2 n3 p q r
  | .node i a b t1 t2, p, q, r =>
    decide (0 < a) && decide (0 < b) &&
    match i with
    | 0 => checkTree lf t1 p (cut a b p q) r && checkTree lf t2 (cut a b p q) q r
    | 1 => checkTree lf t1 q (cut a b q r) p && checkTree lf t2 (cut a b q r) r p
    | _ => checkTree lf t1 r (cut a b r p) q && checkTree lf t2 (cut a b r p) p q

def leafL (c : Cell) (u1 u2 u3 n1 n2 _n3 : Nat) (p q r : Pt) : Bool :=
  decide (0 < u1 + u2 + u3) && (u3 == 0 || (ge49 p && ge49 q && ge49 r)) &&
  triOK c (formL c u1 u2 u3 n1 n2) p q r

def leafH (c : Cell) (u1 u2 u3 n1 n2 n3 : Nat) (p q r : Pt) : Bool :=
  decide (0 < u1 + u2 + u3) && triOK c (formH c u1 u2 u3 n1 n2 n3) p q r

/-- Check of one cell: nonnegative multipliers, `y0 λ + y1 (1 - λ) > 0` at both ends, and both sides. -/
def checkCell (c : Cell) (tL tH : Tree) : Bool :=
  decide (0 ≤ c.al) && decide (0 ≤ c.be) && decide (0 ≤ c.ga) && decide (0 ≤ c.ka) &&
  decide (0 < c.y0 * c.l0 + c.y1 * (1024 - c.l0)) && decide (0 < c.y0 * c.l1 + c.y1 * (1024 - c.l1)) &&
  checkTree (leafL c) tL ⟨0, 0, 2⟩ ⟨1, 0, 2⟩ ⟨0, 1, 2⟩ &&
  checkTree (leafH c) tH ⟨0, 0, 1⟩ ⟨1, 0, 1⟩ ⟨0, 1, 1⟩

/-- A rectangle cut into cells. A cell stores its multipliers only: its bounds are those of the rectangle. -/
inductive Tiles where
  | cell (y0 y1 y3 al be ga ka : Int) (tL tH : Tree)
  | cutM (m : Int) (t1 t2 : Tiles)
  | cutL (l : Int) (t1 t2 : Tiles)

def checkTiles : Tiles → Int → Int → Int → Int → Bool
  | .cell y0 y1 y3 al be ga ka tL tH, m0, m1, l0, l1 => checkCell ⟨m0, m1, l0, l1, y0, y1, y3, al, be, ga, ka⟩ tL tH
  | .cutM m t1 t2, m0, m1, l0, l1 => checkTiles t1 m0 m l0 l1 && checkTiles t2 m m1 l0 l1
  | .cutL l t1 t2, m0, m1, l0, l1 => checkTiles t1 m0 m1 l0 l && checkTiles t2 m0 m1 l l1

end High
end DenseHalfK4Free
