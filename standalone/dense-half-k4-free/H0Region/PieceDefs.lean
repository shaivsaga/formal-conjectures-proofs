module

public import H0Region.CellTree

/-! # Certificate of one `λ`-interval: both regimes of the threshold `q` (core Lean only) -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

/-- Numbers have unit `2^-20`. `t1`: threshold exactly `q1`, `j ≤ js`. `t2`: `j = js` and `q` runs through consecutive
intervals, given by their right ends, from `q1` past `1/2`. -/
structure Piece where
  (A0 A1 dl u q1 js : Nat)
  t1 : Tree
  t2 : List (Nat × Tree)

def Piece.row (P : Piece) (qa qb : Nat) : Row Dy := ⟨q20 P.A0, q20 P.A1, q20 P.dl, q20 P.u, q20 qa, q20 qb⟩
def Piece.box (P : Piece) (j0 : Nat) : Box Dy :=
  ⟨q20 (P.A0 - P.js), q20 (P.A1 - j0), q20 j0, q20 P.js, q20 0, q20 1048576, q20 0, q20 524288, q20 0, q20 1048576⟩

def chk2 (P : Piece) : Nat → List (Nat × Tree) → Bool
  | qa, [] => Nat.blt 524288 qa
  | qa, (qb, t) :: L => Nat.ble qa 524288 && chk (P.row qa qb) t (P.box P.js) && chk2 P qb L

/-- Side conditions: `0 < js < q1 ≤ 1/2`, `1/2 < A0 - js`, `A1 ≤ 3/4`, `u ≤ 1/128`. -/
def Piece.side (P : Piece) : Bool :=
  Nat.blt 0 P.js && Nat.blt P.js P.q1 && Nat.ble P.q1 524288 && Nat.blt (524288 + P.js) P.A0 && Nat.ble P.A1 786432 &&
    Nat.ble P.u 8192
def Piece.ok1 (P : Piece) : Bool := chk (P.row P.q1 P.q1) P.t1 (P.box 0)
def Piece.ok2 (P : Piece) : Bool := chk2 P P.q1 P.t2

/-- A slab `(la0, la1, delta, u0)` of `h0region_cell.txt`, in units of `10^-5`. -/
abbrev Slab := Nat × Nat × Nat × Nat

/-- Header `(A0, A1, dl, u)` of a proved piece. -/
abbrev Head := Nat × Nat × Nat × Nat
def Piece.head (P : Piece) : Head := (P.A0, P.A1, P.dl, P.u)

/-- `a / 10^5 ≤ b / 2^20` and the reverse. -/
def dle (a b : Nat) : Bool := Nat.ble (a * 1048576) (b * 100000)
def bled (b a : Nat) : Bool := Nat.ble (b * 100000) (a * 1048576)

/-- The heads that dominate `(delta, u0)` cover `[x, la1]`, where `x` is in units `2^-20`. -/
def covers (s : Slab) : List Head → Nat → Bool
  | [], _ => false
  | (A0, A1, dl, u) :: L, x =>
    if dle s.2.2.1 dl && dle s.2.2.2 u && Nat.ble A0 x && Nat.ble x A1 then dle s.2.1 A1 || covers s L A1 else covers s L x
def slabOK (H : List Head) (s : Slab) : Bool := covers s H (s.1 * 1048576 / 100000)

end DenseHalfK4Free.H0R.Cell
