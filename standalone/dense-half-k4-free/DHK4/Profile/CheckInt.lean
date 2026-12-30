module

/-!
# PROFILE checker on integers

Cells and witnesses are natural numbers in millionths. Inside `cub` everything is scaled by `4·10⁶`, so the
quarter points in `h` and the half points in `G` are integers. No `Rat`, no `Real`, no lists.
This file has no imports. Soundness is in `CheckSound.lean`.
-/

@[expose] public section

namespace DHK4.Profile.Ck

/-- `0 ≤ x`. -/
def nn : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false
/-- `0 < x`. -/
def ps : Int → Bool
  | .ofNat n => Nat.ble 1 n
  | .negSucc _ => false

structure R4 where
  a : Int
  b : Int
  c : Int
  d : Int

/-- `12996 · scale³` times the chosen lower bound `wv`. -/
def wI (kind : Nat) (h e g : Int) : Int :=
  match kind with
  | 0 => 3400 * 4000000 * ((4000000 - h) * (4000000 - h))
  | 1 => 54400000000000000000000 + (h - 2000000) * ((4 * h + 2 * 4000000) * (850 * 4000000 - 6498 * e) - 51984000000 * (2 * g + 2000000))
  | 2 => 103968000000000000 * (2 * g + e - (h - 2000000))
  | _ => 25992000000 * ((g + 2000000 + e) * 4000000 - h * (3 * 2000000 - h))

/-- Coefficients in `p` of the scaled `h Φ`. -/
def cub (r b s z A B V w h e g : Int) : R4 :=
  let t := 4000000 - h
  let a := h - 2000000
  let T := 2 * s + a
  let y := (e + g) * 4000000
  let J := 24000000 * b * (s + a)
  let bb := b * b
  let K := 25992000000 * e - 151 * ((4000000 - r) * (4000000 - r))
  let mb := 4000000 - b
  let C := 4000000 * K + 51984000000 * (g * A + 4000000 * V)
  let zD := 207936000000000000 * z
  let U0 := zD * (3 * y) + z * z * (51984000000 * (t * t) - 3 * w)
  let U1 := -(zD * (3 * a + 2 * t))
  let gB := 576000000000000000000 * (g * B)
  let q := 119771136000000000000000000000000000000 * (mb * g)
  ⟨h * (119771136000000000000000000000000000000 * (T * y) - J * U0 - 2304000000000000000000000000 * (t * C) + gB * (2 * w - 51984000000 * y)) + q * y,
   h * (2304000000000000000000000000 * (C - mb * K) + gB * (51984000000 * a) - 119771136000000000000000000000000000000 * (T * a + s * s) - (J * U1 + bb * U0)) - q * (r + a),
   -(h * (831744000000000000000000 * J + bb * U1)),
   -(h * (831744000000000000000000 * bb))⟩

/-- Three times the Bernstein controls in `p` on `[u, v]`. -/
def bern (k : R4) (u v : Int) : R4 :=
  ⟨3 * (k.a + u * (k.b + u * (k.c + u * k.d))),
   3 * k.a + (2 * u + v) * k.b + u * (u + 2 * v) * k.c + 3 * (u * u * v) * k.d,
   3 * k.a + (u + 2 * v) * k.b + v * (2 * u + v) * k.c + 3 * (u * v * v) * k.d,
   3 * (k.a + v * (k.b + v * (k.c + v * k.d)))⟩

/-- Twice the Bernstein controls in `G`, for the four controls in `p`. -/
structure R12 where
  x : R4
  y : R4
  z : R4

def lift2 (u v w : R4) : R12 :=
  ⟨⟨2 * u.a, 2 * u.b, 2 * u.c, 2 * u.d⟩,
   ⟨4 * v.a - (u.a + w.a), 4 * v.b - (u.b + w.b), 4 * v.c - (u.c + w.c), 4 * v.d - (u.d + w.d)⟩,
   ⟨2 * w.a, 2 * w.b, 2 * w.c, 2 * w.d⟩⟩

/-- The five Bernstein controls in `h`, up to the factor 36. -/
def pos5 (a b c d f : Int) : Bool :=
  ps a && ps (144 * b + 48 * d - 39 * a - 108 * c - 9 * f) &&
  ps (26 * a + 240 * c + 26 * f - 128 * b - 128 * d) &&
  ps (48 * b + 144 * d - 9 * a - 108 * c - 39 * f) && ps f

def pos54 (a b c d f : R4) : Bool :=
  pos5 a.a b.a c.a d.a f.a && pos5 a.b b.b c.b d.b f.b &&
  pos5 a.c b.c c.c d.c f.c && pos5 a.d b.d c.d d.d f.d

def pos512 (a b c d f : R12) : Bool :=
  pos54 a.x b.x c.x d.x f.x && pos54 a.y b.y c.y d.y f.y && pos54 a.z b.z c.z d.z f.z

def val (r b s z A B V : Int) (kind : Nat) (u v h e g : Int) : R4 :=
  bern (cub r b s z A B V (wI kind h e g) h e g) u v

def row (r b s z A B V : Int) (kind : Nat) (u v g0 g1 g2 e h : Int) : R12 :=
  lift2 (val r b s z A B V kind u v h e g0) (val r b s z A B V kind u v h e g1)
    (val r b s z A B V kind u v h e g2)

def signE (r b s z A B V : Int) (kind : Nat) (l h1 g G p0 p1 e : Int) : Bool :=
  pos512 (row r b s z A B V kind (4 * p0) (4 * p1) (4 * g) (2 * (g + G)) (4 * G) (4 * e) (4 * l))
    (row r b s z A B V kind (4 * p0) (4 * p1) (4 * g) (2 * (g + G)) (4 * G) (4 * e) (3 * l + h1))
    (row r b s z A B V kind (4 * p0) (4 * p1) (4 * g) (2 * (g + G)) (4 * G) (4 * e) (2 * l + 2 * h1))
    (row r b s z A B V kind (4 * p0) (4 * p1) (4 * g) (2 * (g + G)) (4 * G) (4 * e) (l + 3 * h1))
    (row r b s z A B V kind (4 * p0) (4 * p1) (4 * g) (2 * (g + G)) (4 * G) (4 * e) (4 * h1))

/-- All 120 controls. -/
def signs (l h1 e E g G p0 p1 r b s z A B V : Int) (kind : Nat) : Bool :=
  signE (4 * r) (4 * b) (4 * s) (4 * z) (4 * A) (4 * B) (4 * V) kind l h1 g G p0 p1 e &&
  signE (4 * r) (4 * b) (4 * s) (4 * z) (4 * A) (4 * B) (4 * V) kind l h1 g G p0 p1 E

/-- `α x² + β x + γ ≥ 0` on `[u, v]`, for `α ≥ 0`. -/
def quad (α β γ u v : Int) : Bool :=
  nn α && ((nn (α * u * u + β * u + γ) && nn (2 * α * u + β)) ||
    (nn (α * v * v + β * v + γ) && nn (-(2 * α * v + β))) ||
    (ps α && nn (4 * α * γ - β * β)))

/-- `α x² + β x + γ > 0` on `[u, v]`, for `α ≥ 0`. -/
def quadPos (α β γ u v : Int) : Bool :=
  nn α && ((ps (α * u * u + β * u + γ) && nn (2 * α * u + β)) ||
    (ps (α * v * v + β * v + γ) && nn (-(2 * α * v + β))) ||
    (ps α && ps (4 * α * γ - β * β)))

/-- An upper bound for `xcap`, in units of `10⁻¹²`. It is tested, not trusted. -/
def capX (l e g : Int) : Int :=
  let n := (1000000 - l - e - 2 * g) * 25992 - 151 * 1000000
  if nn (25992 * 1000000 - 2 * n) then n * 1000000000000 / (25992 * 1000000) + 1
  else (1000000 - l - 2 * e - 2 * g) * 12996 * 1000000000000 / (12996 * 1000000 - 25992 * e + 151 * 1000000) + 1

def capOK (l e g X : Int) : Bool :=
  let n := (1000000 - l - e - 2 * g) * 25992 - 151 * 1000000
  if nn (25992 * 1000000 - 2 * n) then nn (X * (25992 * 1000000) - n * 1000000000000)
  else nn (X * (12996 * 1000000 - 25992 * e + 151 * 1000000) - (1000000 - l - 2 * e - 2 * g) * 12996 * 1000000000000)

/-- The conditions for high degrees past `r`. -/
def right (l E g G r b s A B V X : Int) : Bool :=
  let P := 1000000000000 - r * 1000000
  let small := nn (1000000000000 - 2 * X)
  let need := if small then 302 * (P * P - (1000000000000 - X) * (1000000000000 - X))
    else X * (25992 * E * 1000000 - 151 * 1000000000000) - 12996 * E * 1000000 * 1000000000000 + 302 * (P * P)
  let AB := A * 1000000000000 - B * X
  nn (25992 * (V * 1000000 * 1000000000000 + g * AB) - need) && nn (25992 * (V * 1000000 * 1000000000000 + G * AB) - need) &&
  (nn (b - 1000000) ||
    (let S1 := 604 * (1000000 - r)
     let S2 := 25992 * E - 151 * 1000000
     let S := if small then S1 else if nn (S2 - S1) then S2 else S1
     let R := (1000000 - b) * (S * l + 25992 * 1000000 * G)
     let m := 2 * 1000000 - b
     nn (m * r - 2 * 1000000 * s) &&
     quad (25992 * l * (m * m)) (-(103968 * l * m * s * 1000000000000) - 4 * R * 1000000000000)
       (103968 * l * (s * s) * (1000000000000 * 1000000000000) + 4 * R * 1000000000000 * (r * 1000000)) (r * 1000000) X))

/-- The scalar conditions of a sign leaf. -/
def side (l h1 e E g G r b s z A B V : Int) (kind : Nat) : Bool :=
  ps l && ps (1000000 - h1) && ps (12996 * e - 302 * 1000000) && ps (1700 * 1000000 - 12996 * e) && nn g &&
  ps r && ps (1000000 - 2 * r) &&
  ps (302 * (r * r) - (12996 * E - 302 * 1000000) * (1000000 - 2 * r)) &&
  nn b && nn (1000000 - b) && nn B && nn V && nn (2 * (s + l) - 1000000) &&
  (nn (z - 1000000) || nn (-z) && nn z) &&
  (match kind with
    | 0 => nn (1000000 - 2 * h1)
    | 1 => nn (2 * l - 1000000)
    | _ => true) &&
  quad (2 * B) ((2 * 1000000 - 2 * A - B) * 1000000) ((A - 2 * r) * 1000000000000) 0 r &&
  (let X := capX l e g
   capOK l e g X && (nn (r * 1000000 - X) || right l E g G r b s A B V X))

/-- An empty cell. -/
def void (l h1 e g p0 p1 : Int) : Bool :=
  ps (l + p0 - 1000000) || ps (2 * (e + g) - p1) ||
  (ps (6 * 1000000 * g - 2 * ((1000000 - l) * (1000000 - l)) - 3 * 1000000 * (l - 500000 - e)) &&
   ps (6 * 1000000 * g - 2 * ((1000000 - h1) * (1000000 - h1)) - 3 * 1000000 * (h1 - 500000 - e)))

/-- A certificate tree: splits of `h, ε, G, p`, empty cells and sign leaves. -/
inductive Tree where
  | H (m : Nat) (a b : Tree)
  | E (m : Nat) (a b : Tree)
  | G (m : Nat) (a b : Tree)
  | P (m : Nat) (a b : Tree)
  | V
  | T (r b s z A B V kind : Nat)

def leaf (l h1 e E g G p0 p1 r b s z A B V : Int) (kind : Nat) : Bool :=
  side l h1 e E g G r b s z A B V kind && signs l h1 e E g G p0 p1 r b s z A B V kind

def run : Tree → Int → Int → Int → Int → Int → Int → Int → Int → Bool
  | .H m a b, l, h1, e, E, g, G, p0, p1 =>
    run a l (Int.ofNat m) e E g G p0 p1 && run b (Int.ofNat m) h1 e E g G p0 p1
  | .E m a b, l, h1, e, E, g, G, p0, p1 =>
    run a l h1 e (Int.ofNat m) g G p0 p1 && run b l h1 (Int.ofNat m) E g G p0 p1
  | .G m a b, l, h1, e, E, g, G, p0, p1 =>
    run a l h1 e E g (Int.ofNat m) p0 p1 && run b l h1 e E (Int.ofNat m) G p0 p1
  | .P m a b, l, h1, e, E, g, G, p0, p1 =>
    run a l h1 e E g G p0 (Int.ofNat m) && run b l h1 e E g G (Int.ofNat m) p1
  | .V, l, h1, e, _, g, _, p0, p1 => void l h1 e g p0 p1
  | .T r b s z A B V k, l, h1, e, E, g, G, p0, p1 =>
    leaf l h1 e E g G p0 p1 (Int.ofNat r) (Int.ofNat b) (Int.ofNat s) (Int.ofNat z)
      (Int.ofNat A) (Int.ofNat B) (Int.ofNat V) k

/-- The convex quadratic in `ε` of the small deficit test at `G = γ`. -/
def smallQ (l e E p γ : Int) : Bool :=
  let τ := 1000000 - l
  let i := if nn (2 * l - 1000000) then 0 else τ * p
  quadPos (51984 * 1000000 * p - 51984 * i)
    (103968 * 1000000 * p * γ - i * (51984 * γ - 302 * 1000000) - 25992 * 1000000 * τ * γ)
    (151 * τ * p * 1000000000000 + 51984 * 1000000 * p * (γ * γ) + 302 * 1000000 * i * γ
      - τ * γ * (51984 * γ + 151 * 1000000) * 1000000) e E

/-- The `g₀, p₀` test. -/
def small (l e E g p : Int) : Bool :=
  ps p && ps (1000000 - 2 * p) && ps (1000000 - l - p) &&
  ps (13600 * 1000000 * ((1000000 + 2 * p) * (1000000 + 2 * p)) - 12996 * (1000000 * ((1000000 - 2 * p) * (1000000 - 2 * p))
    + 8 * 1000000 * p * (1000000 - 2 * p + 4 * E + 4 * g) + 16 * (p * p) * (1000000 + 2 * E))) &&
  smallQ l e E p 0 && smallQ l e E p g

def top (h e G : Int) : Bool :=
  nn (6 * 1000000 * G - 2 * ((1000000 - h) * (1000000 - h)) - 3 * 1000000 * (h - 500000 - e))

/-- The part of the root test that does not depend on the tree. -/
def rootOK (l h1 e E g G p : Int) : Bool :=
  ps l && ps (1000000 - h1) && ps (12996 * e - 302 * 1000000) && nn g && top l e G && top h1 e G &&
  (nn (-g) || small l e E g p)

end DHK4.Profile.Ck

namespace DHK4.Profile
open Ck

/-- A window `λ ∈ [l, u]`, `density ∈ [1/2 + e, 1/2 + E]` in millionths, with its `g₀, G₁, p₀` and tree. -/
structure Cert where
  l : Nat
  u : Nat
  e : Nat
  E : Nat
  g : Nat
  G : Nat
  p : Nat
  tree : Tree

def check (c : Cert) : Bool :=
  rootOK (Int.ofNat c.l) (Int.ofNat c.u) (Int.ofNat c.e) (Int.ofNat c.E) (Int.ofNat c.g) (Int.ofNat c.G)
    (Int.ofNat c.p) &&
  run c.tree (Int.ofNat c.l) (Int.ofNat c.u) (Int.ofNat c.e) (Int.ofNat c.E) (Int.ofNat c.g)
    (Int.ofNat c.G) 0 (1000000 - Int.ofNat c.l)

end DHK4.Profile
