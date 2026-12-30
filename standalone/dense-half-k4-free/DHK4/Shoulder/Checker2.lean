module

public import DHK4.Shoulder.Checker

/-! Checker, version 2: missed-mass floor, quadratic cut, `ξ ≥ 0`, floor for `Q ≤ 0`,
adjustable halving depth. Computation only. -/

@[expose] public section

namespace DHK4.Shoulder

/-- Halving with two cuts: a linear one `N` and a second one `Q`. -/
def refute2 : ℕ → Cub → Lin → Cub → Bool
  | 0, P, N, Q => decide (0 < P.lb) || decide (0 < N.lb) || decide (0 < Q.lb)
  | m + 1, P, N, Q => decide (0 < P.lb) || decide (0 < N.lb) || decide (0 < Q.lb) ||
      (refute2 m P.xl.swap N.xl.swap Q.xl.swap && refute2 m P.xr.swap N.xr.swap Q.xr.swap)

/-- Coefficients after `x = X u`, `y = Yb v`. -/
def scaleQ (X Yb : ℚ) (c : Fin 10 → ℚ) : Fin 10 → ℚ :=
  ![c 0, c 1 * X, c 2 * Yb, c 3 * X ^ 2, c 4 * (X * Yb), c 5 * Yb ^ 2,
    c 6 * X ^ 3, c 7 * (X ^ 2 * Yb), c 8 * (X * Yb ^ 2), c 9 * Yb ^ 3]

/-- `0 < c(x, y)` on `0 ≤ x ≤ X`, `0 ≤ y ≤ Yb`, `y ≤ x + A`, `q(x, y) ≤ 0`. -/
def cubOK2 (fuel S : ℕ) (X Yb A : ℚ) (c q : Fin 10 → ℚ) : Bool :=
  decide (0 < X) && decide (0 < Yb) && decide (0 < S) &&
  refute2 fuel (roundCub S (scaleQ X Yb c)) ⟨⌊-A * S⌋, ⌊-X * S⌋, ⌊Yb * S⌋⟩
    (roundCub S (scaleQ X Yb q))

/-- Floor data, all over `10^6`: `∫_I d_L ≤ V + π |I|`, the regimes `i1, i2`, the bound `r0` for
the mean inner degree and the missed-mass floor `M0`. `mode = 0` uses `r0 ≥ 1/2 - s` only. -/
structure Flo where
  (mode : ℕ) (V pi i1 i2 r0 M0 : ℤ)

inductive Cert2
  | se (m : ℤ) (l r : Cert2)
  | sh (m : ℤ) (l r : Cert2)
  | sG (m : ℤ) (l r : Cert2)
  | sw (m : ℤ) (l r : Cert2)
  | dC
  | dD
  | dX
  | dY (Yb : ℤ)
  | dL (Yb : ℤ) (ps : List ℤ)
  | dM (kind : ℕ) (s i : ℤ) (f : Flo)
  | sg (fuel : ℕ) (Yb : ℤ) (ps : List ℤ) (kind : ℕ) (s i : ℤ) (f : Flo)
      (r z al be p mu th : ℤ)

namespace Cell

def sOK2 (C : Cell) (s i : ℚ) (kd : ℕ) : Bool :=
  if kd = 4 then decide (0 < cQ - C.e1 / 2) && decide (cQ - C.e0 / 2 ≤ C.G0) &&
      decide (s ≤ 1 / 2 - C.G1 / (2 * (cQ - C.e1 / 2)))
  else C.sOK s i kd

/-- `lam`-monotonicity of the low-half expressions. -/
def mono (C : Cell) : Bool :=
  decide (8 * (cQ - C.e0 / 2) * C.h1 ≤ 1 / 2)

def xiBad (C : Cell) : Bool :=
  C.good && C.mono && decide (C.w1 + (C.h1 - 1 / 2) / 2 - C.e1 / 2 - C.G1 + 2 * C.h1 * C.G1 -
    4 * C.h1 ^ 2 * (cQ - C.e1 / 2) < 0)

/-- Coefficients of the balance test in `(i - i2, ρ)`; `d = 0` or `d = e/2 - F`. -/
def balCoef (C : Cell) (V pi i2 e d : ℚ) : Fin 10 → ℚ :=
  let m := 1 / 2 + e - pi
  let t := 1 - C.h1
  ![4 * cQ * i2 ^ 2 - d * (1 - 2 * i2), 8 * cQ * i2 + 2 * d,
    V - m * i2 + 8 * cQ * i2 * t + 2 * d * t, 4 * cQ, -m + 8 * cQ * t,
    e * C.h0 + C.G0 - C.w1 + 4 * cQ * t ^ 2, 0, 0, 0, 0]

def avgOK (C : Cell) (s V pi i1 i2 r0 : ℚ) : Bool :=
  let c1 := cQ - C.e1 / 2
  C.mono && decide (0 ≤ V) && decide (0 ≤ i1) && decide (i1 / 2 ≤ V + pi * i1) &&
  decide (i2 ≤ C.h0 - 1 / 2) && decide (pi ≤ r0) && decide (V + pi * r0 ≤ r0 ^ 2) &&
  quadPos (4 * c1) (pi + 2 * C.G1 - 8 * c1 * C.h1)
    (V - C.w1 - (C.h1 - 1 / 2) / 2 + C.e1 / 2 + C.G1 - 2 * C.h1 * C.G1 + 4 * c1 * C.h1 ^ 2)
    i1 i2 &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (C.balCoef V pi i2 C.e0 0) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (C.balCoef V pi i2 C.e1 0) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (C.balCoef V pi i2 C.e0 (C.e0 / 2 - FQ)) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (C.balCoef V pi i2 C.e1 (C.e1 / 2 - FQ))

def floOK (C : Cell) (s : ℚ) (f : Flo) : Bool :=
  let r0 := val f.r0
  let M0 := val f.M0
  decide (0 < r0) && decide (r0 < 1) && decide (0 ≤ M0) &&
  decide (M0 * (1 - r0) ≤ 2 * C.w0 + C.h0 * (1 - r0) - 1 / 2 - C.e1 - 2 * C.G1 ∨ M0 = 0) &&
  (if f.mode = 0 then decide (1 / 2 - s ≤ r0)
   else C.avgOK s (val f.V) (val f.pi) (val f.i1) (val f.i2) r0)

/-- The quadratic cut `x (s - x + Y - M0) ≤ D - t M0`. -/
def cutQ (C : Cell) (s M0 : ℚ) : Fin 10 → ℚ :=
  ![-(C.D1 - (1 - C.h1) * M0), s - M0, 0, -1, 1, 0, 0, 0, 0, 0]

end Cell

def cornerPos2 (fuel S : ℕ) (P : Par) (Yb a1 : ℚ) (q : Fin 10 → ℚ) (e t G : ℚ) : Bool :=
  cubOK2 fuel S P.X Yb a1 (coefA P e t G) q && cubOK2 fuel S P.X Yb a1 (coefB P e t G) q

namespace Cell

def signOK2 (C : Cell) (fuel : ℕ) (M0 Yb pl : ℚ) (s r z al be p mu th : ℚ) : Bool :=
  let P := C.par Yb pl s r z al be p mu th
  let t0 := 1 - C.h1
  let t1 := 1 - C.h0
  let a1 := C.h1 - 1 / 2 - M0
  let q := C.cutQ s M0
  let S := 100000000000
  decide (0 < pl) && decide (0 ≤ p) && decide (0 ≤ mu) && decide (0 ≤ th) && decide (0 < r) &&
  decide (r < 1 / 2) && decide (P.X ≤ r) &&
  decide ((C.e1 / 2 - FQ) * (1 - 2 * r) < FQ * r ^ 2) &&
  (cornerPos2 fuel S P Yb a1 q C.e0 t0 C.G0 && cornerPos2 fuel S P Yb a1 q C.e0 t0 C.G1 &&
   cornerPos2 fuel S P Yb a1 q C.e0 t1 C.G0 && cornerPos2 fuel S P Yb a1 q C.e0 t1 C.G1 &&
   cornerPos2 fuel S P Yb a1 q C.e1 t0 C.G0 && cornerPos2 fuel S P Yb a1 q C.e1 t0 C.G1 &&
   cornerPos2 fuel S P Yb a1 q C.e1 t1 C.G0 && cornerPos2 fuel S P Yb a1 q C.e1 t1 C.G1)

end Cell

def check2 : Cert2 → Cell → Bool
  | .se m l r, C => check2 l { C with e1 := val m } && check2 r { C with e0 := val m }
  | .sh m l r, C => check2 l { C with h1 := val m } && check2 r { C with h0 := val m }
  | .sG m l r, C => check2 l { C with G1 := val m } && check2 r { C with G0 := val m }
  | .sw m l r, C => check2 l { C with w1 := val m } && check2 r { C with w0 := val m }
  | .dC, C => check .dC C
  | .dD, C => check .dD C
  | .dX, C => C.xiBad
  | .dY Yb, C => check (.dY Yb) C
  | .dL Yb ps, C => check (.dL Yb ps) C
  | .dM kd s i f, C => C.good && C.sOK2 (val s) (val i) kd && C.floOK (val s) f &&
      decide (C.D1 < (1 - C.h1) * val f.M0)
  | .sg fuel Yb ps kd s i f r z al be p mu th, C =>
      C.rootOK (val Yb) && C.sOK2 (val s) (val i) kd && C.floOK (val s) f &&
        C.signOK2 fuel (val f.M0) (val Yb) (C.chain (C.kap (val Yb)) 0 ps) (val s) (val r)
          (val z) (val al) (val be) (val p) (val mu) (val th)

end DHK4.Shoulder
