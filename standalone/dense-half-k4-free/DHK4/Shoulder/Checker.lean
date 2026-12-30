module

public import DHK4.Shoulder.PolyPos

/-! The certificate format and its checker. Computation only, no graph. -/

@[expose] public section

namespace DHK4.Shoulder

/-- `4c - 1/4` with `c = 425/6498`. -/
def cQ : ℚ := 425 / 6498
def FQ : ℚ := 4 * cQ - 1 / 4

/-- A box for `(eps, lam, G, w)`. -/
structure Cell where
  (e0 e1 h0 h1 G0 G1 w0 w1 : ℚ)

/-- Certificate tree. Every integer stands for itself over `10^6`. -/
inductive Cert
  | se (m : ℤ) (l r : Cert)
  | sh (m : ℤ) (l r : Cert)
  | sG (m : ℤ) (l r : Cert)
  | sw (m : ℤ) (l r : Cert)
  | dC
  | dD
  | dY (Yb : ℤ)
  | dL (Yb : ℤ) (ps : List ℤ)
  | sg (Yb : ℤ) (ps : List ℤ) (kind : ℕ) (s i r z al be p mu th : ℤ)

def val (n : ℤ) : ℚ := n / 1000000

namespace Cell

/-- Upper bound for `(lam - 1/2)(1 - lam)`. -/
def atU (C : Cell) : ℚ :=
  if C.h1 ≤ 3 / 4 then (C.h1 - 1 / 2) * (1 - C.h1)
  else if 3 / 4 ≤ C.h0 then (C.h0 - 1 / 2) * (1 - C.h0) else 1 / 16

def D1 (C : Cell) : ℚ := C.atU + 2 * C.w1 - C.e0 - C.G0

def cx (C : Cell) : ℚ := C.e0 / 2 + FQ / 4

def good (C : Cell) : Bool :=
  decide (2 * FQ < C.e0) && decide (1 / 2 < C.h0) && decide (C.h1 < 1) && decide (0 ≤ C.G0) &&
  decide (0 ≤ C.w0)

def rootOK (C : Cell) (Yb : ℚ) : Bool :=
  C.good && decide (0 < Yb) && decide ((1 / 2 - C.G0 / C.h1) / 2 ≤ Yb) &&
  decide (0 ≤ Yb * Yb - (1 / 2 - C.G0 / C.h1) * Yb + C.cx)

def kap (C : Cell) (Yb : ℚ) : ℚ := Yb / C.cx

/-- Bootstrapped threshold; returns the last `p`, or `0` on failure. -/
def chain (C : Cell) (κ : ℚ) : ℚ → List ℤ → ℚ
  | pp, [] => pp
  | pp, n :: ps =>
    let p := val n
    if 0 < p ∧ (1 / 2 - p) ^ 2 / 4 + 2 * p * ((1 / 2 - p) / 2 +
        (C.e1 + C.G1 - pp * (1 / 2 - p - (1 - C.h0) - κ * C.D1))) +
        2 * p ^ 2 * (1 / 2 + C.e1) < 4 * cQ * (1 / 2 + p) ^ 2
    then chain C κ p ps else 0

def quadPos (A B E x y : ℚ) : Bool :=
  decide (0 < A * x ^ 2 + B * x + E) && decide (0 < A * y ^ 2 + B * y + E) &&
  (decide (A ≤ 0) || decide (-B ≤ 2 * A * x) || decide (2 * A * y ≤ -B) ||
    decide (B ^ 2 < 4 * A * E))

def indOK (C : Cell) (i : ℚ) : Bool :=
  let A := 4 * cQ * (1 - C.h1) ^ 2 - C.w1
  let B := -((1 - 8 * cQ) * (1 - C.h0) * i)
  let E := 4 * cQ * i ^ 2
  let d := C.e1 / 2 - FQ
  let x := C.e0 * i / (C.e0 * C.h1 + C.G1)
  let y := (C.e0 * i + C.G1) / (C.e0 * C.h0 + C.G1)
  decide (0 < i) && decide (i < C.h0) && quadPos A B E x y &&
    quadPos A (B + 2 * d * (1 - C.h1)) (E + d * (2 * i - 1)) x y

def sOK (C : Cell) (s i : ℚ) : ℕ → Bool
  | 0 => decide (s ≤ 2 * C.w0 - C.e1 - 2 * C.G1)
  | 1 => decide (s * (C.h0 - 1 / 2) ≤ C.e0 / 2 - C.w1) &&
      decide (s * (C.h1 - 1 / 2) ≤ C.e0 / 2 - C.w1)
  | 2 => decide (0 ≤ s) && decide (0 < cQ - C.e1 / 2 - C.G1) && decide (C.w1 ≤ cQ) &&
      decide (cQ - C.w0 < (C.h0 - 1 / 2) / 2) &&
      decide (s * (1 / 2 - (cQ - C.w1) / (C.h1 - 1 / 2)) ≤ cQ - C.e1 / 2 - C.G1)
  | _ => decide (s ≤ 1 / 2 - i) && C.indOK i

end Cell

/-- All constants of one sign leaf. -/
structure Par where
  (X s r z al be p mu th pl q J aU cw w : ℚ)

/-- First test polynomial at a corner `(e, t, G)`. -/
def coefA (P : Par) (e t G : ℚ) : Fin 10 → ℚ :=
  let h := 1 - t
  let R := (e + G) / 2 - h * (e / 2 - FQ / 4) - (h - 1 / 2) * G - P.pl * (P.aU - e - G) -
    P.q * G + 2 * P.z * G - P.z ^ 2 * h
  ![P.cw * P.w + P.be * (e + G) + P.th * R, -(P.al * t + P.mu * P.aU), -(P.be * t),
    -(P.mu * t), (1 + P.mu - P.th) * t, P.th * t, 0, 0, 0, 0]

/-- Second test polynomial at a corner, from the coefficients of the first. -/
def coefB (P : Par) (e t G : ℚ) : Fin 10 → ℚ :=
  let a := coefA P e t G
  let a0 := a 0
  let a1 := a 1
  let a2 := a 2
  let a3 := a 3
  let a4 := a 4
  let a5 := a 5
  let K := e / 2 - FQ * (1 - P.r) ^ 2
  let k0 := K / 2 + G * P.r
  let k1 := K + G
  ![a0 / 2 - t * k0, a1 / 2 - a0 + t * k1, a2 / 2 + a0 - t * (K + P.p * P.J * k0),
    a3 / 2 - a1, a4 / 2 - a2 + a1 - t * (2 * P.p * k0 - P.p * P.J * k1),
    a5 / 2 + a2 - t * (P.p * P.J * K - 2 * P.p * k0), -a3, -a4 + a3 + t * (2 * P.p * k1),
    -a5 + a4 - t * (2 * P.p * K + 2 * P.p * k1), a5 + t * (2 * P.p * K)]

def cornerPos (fuel S : ℕ) (P : Par) (Yb a1 e t G : ℚ) : Bool :=
  cubOK fuel S P.X Yb a1 (coefA P e t G) && cubOK fuel S P.X Yb a1 (coefB P e t G)

namespace Cell

def par (C : Cell) (Yb pl s r z al be p mu th : ℚ) : Par :=
  let cw := 2 * al + mu * (C.h0 - 1 / 2 + s) - 2 * th * pl
  { X := 1 - C.h0 - C.cx / Yb, s, r, z, al, be, p, mu, th, pl,
    q := max (1 - C.h0) ((C.e1 / 2 + C.G1 + FQ / 4) / pl),
    J := C.h1 - 1 / 2 - s, aU := C.atU, cw := cw, w := if 0 ≤ cw then C.w0 else C.w1 }

def signOK (C : Cell) (Yb pl : ℚ) (s r z al be p mu th : ℚ) : Bool :=
  let P := C.par Yb pl s r z al be p mu th
  let t0 := 1 - C.h1
  let t1 := 1 - C.h0
  let a1 := C.h1 - 1 / 2
  decide (0 < pl) && decide (0 ≤ p) && decide (0 ≤ mu) && decide (0 ≤ th) && decide (0 < r) &&
  decide (r < 1 / 2) && decide (P.X ≤ r) &&
  decide ((C.e1 / 2 - FQ) * (1 - 2 * r) < FQ * r ^ 2) &&
  (cornerPos 13 10000000000 P Yb a1 C.e0 t0 C.G0 && cornerPos 13 10000000000 P Yb a1 C.e0 t0 C.G1 &&
   cornerPos 13 10000000000 P Yb a1 C.e0 t1 C.G0 && cornerPos 13 10000000000 P Yb a1 C.e0 t1 C.G1 &&
   cornerPos 13 10000000000 P Yb a1 C.e1 t0 C.G0 && cornerPos 13 10000000000 P Yb a1 C.e1 t0 C.G1 &&
   cornerPos 13 10000000000 P Yb a1 C.e1 t1 C.G0 && cornerPos 13 10000000000 P Yb a1 C.e1 t1 C.G1)

end Cell

def check : Cert → Cell → Bool
  | .se m l r, C => check l { C with e1 := val m } && check r { C with e0 := val m }
  | .sh m l r, C => check l { C with h1 := val m } && check r { C with h0 := val m }
  | .sG m l r, C => check l { C with G1 := val m } && check r { C with G0 := val m }
  | .sw m l r, C => check l { C with w1 := val m } && check r { C with w0 := val m }
  | .dC, C => decide ((1 - C.h0) ^ 2 / 3 < C.w0)
  | .dD, C => decide (C.D1 < 0)
  | .dY Yb, C => C.rootOK (val Yb) && decide ((1 - C.h0) * val Yb < C.e0 + C.G0)
  | .dL Yb ps, C =>
      let pl := C.chain (C.kap (val Yb)) 0 ps
      C.rootOK (val Yb) && decide (0 < pl) &&
        decide (C.G1 + pl * C.kap (val Yb) * C.D1 < pl * C.h0)
  | .sg Yb ps kind s i r z al be p mu th, C =>
      C.rootOK (val Yb) && C.sOK (val s) (val i) kind &&
        C.signOK (val Yb) (C.chain (C.kap (val Yb)) 0 ps) (val s) (val r) (val z) (val al)
          (val be) (val p) (val mu) (val th)

end DHK4.Shoulder
