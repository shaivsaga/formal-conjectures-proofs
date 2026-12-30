module

/-! # Order-6 flag certificate: checker (core Lean only)
A graph on 6 labelled vertices is a number `c < 2^15`; the pair `j < i` is bit `i (i-1) / 2 + j`. -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Flag

def pos (i j : Nat) : Nat := if i < j then j * (j - 1) / 2 + i else i * (i - 1) / 2 + j
def bit (c i j : Nat) : Bool := !(Nat.beq i j) && Nat.testBit c (pos i j)

/-- Contains no triangle. -/
def tfree (c : Nat) : Bool :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
   (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)].all
    fun (a, b, d) => !(bit c a b && bit c a d && bit c b d)

def look (mats : List (Nat × List (List Int))) (s a b : Nat) : Int :=
  match mats with
  | [] => 0
  | (s', M) :: rest => if Nat.beq s' s then (M.getD a []).getD b 0 else look rest s a b

def lookSq (sqs : List (Nat × Nat × List (Nat × List Int))) (s : Nat) : Nat × List (Nat × List Int) :=
  match sqs with
  | [] => (1, [])
  | (s', c, rows) :: rest => if Nat.beq s' s then (c, rows) else lookSq rest s

/-- 2000 times the objective `[ab][bc][cd] + [ab][cd][no edge between]/4 - 8/125 + (89/200)(2/5 - [ab])`. -/
def obj (ab bc cd ac ad bd : Bool) : Int :=
  228 + (if ab then -890 else 0) + (if ab && bc && cd then 2000 else 0)
    + (if ab && cd && !ac && !ad && !bc && !bd then 500 else 0)

def F (mats : List (Nat × List (List Int))) (c : Nat) : Int :=
  200 * obj (bit c 0 1) (bit c 1 2) (bit c 2 3) (bit c 0 2) (bit c 0 3) (bit c 1 3)
    - look mats (c % 64) (c / 64 % 16) (c / 1024 % 16)

/-- `w` stores `π i` in its `i`-th octal digit. -/
def dig (w i : Nat) : Nat := w / 8 ^ i % 8
def permOK (w : Nat) : Bool :=
  [0, 1, 2, 3, 4, 5].all (fun i => Nat.blt (dig w i) 6) &&
  Nat.beq (1 <<< dig w 0 ||| 1 <<< dig w 1 ||| 1 <<< dig w 2 ||| 1 <<< dig w 3 ||| 1 <<< dig w 4 ||| 1 <<< dig w 5) 63
def pairs : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
/-- The graph `c`, read through the permutation `w`, is the representative `r`. -/
def isoOK (r c w : Nat) : Bool := pairs.all fun (i, j) => bit r i j == bit c (dig w i) (dig w j)

def entOK (reps : List Nat) : Nat × Nat × Nat → Bool
  | (c, r, w) => Nat.blt r reps.length && permOK w && isoOK (reps.getD r 0) c w

/-- The entries list exactly the triangle-free codes in `[hi - n, hi)`. -/
def cover (hi : Nat) : Nat → List (Nat × Nat × Nat) → Bool
  | 0, L => L.isEmpty
  | n + 1, L =>
    if tfree (hi - (n + 1)) then
      match L with
      | [] => false
      | e :: L' => Nat.beq e.1 (hi - (n + 1)) && cover hi n L'
    else cover hi n L

def clsum (mats : List (Nat × List (List Int))) (r : Nat) : List (Nat × Nat × Nat) → Int
  | [] => 0
  | (c, r', _) :: L => if Nat.beq r' r then F mats c + clsum mats r L else clsum mats r L

def sumsOK (mats : List (Nat × List (List Int))) (L : List (Nat × Nat × Nat)) : Nat → List Int → Bool
  | _, [] => true
  | r, s :: S => decide (clsum mats r L = s) && sumsOK mats L (r + 1) S

def rowSum (a b : Nat) : List (Nat × List Int) → Int
  | [] => 0
  | (q, v) :: L => (q : Int) * v.getD a 0 * v.getD b 0 + rowSum a b L

/-- `c M = Σ q v vᵀ` for every type, entry by entry. Types that do not occur need no table. -/
def sqOK (mats : List (Nat × List (List Int))) (sqs : List (Nat × Nat × List (Nat × List Int))) : Bool :=
  (List.range 64).all fun s =>
    if mats.any fun m => Nat.beq m.1 s then
      Nat.blt 0 (lookSq sqs s).1 && (List.range 16).all fun a => (List.range 16).all fun b =>
        decide (((lookSq sqs s).1 : Int) * look mats s a b = rowSum a b (lookSq sqs s).2)
    else true

end DenseHalfK4Free.H0R.Flag
