/- No imports beyond core Lean: the data shards need no Mathlib in memory. -/
module

/-!
# Kernel checker for cap planes (definitions; soundness is in `CapCheckSound.lean`)

An affine form `c + Σ gᵢ εᵢ ± r`, `|εᵢ| ≤ 1`, encloses a scaled real number. All entries are integers and nothing is rounded.
A box side `[l, h]` in units of `2⁻²⁰` is the form `(l+h) + (h-l) ε` of the variable times `T = 2²¹`. A name such as `E3` says that the
form encloses the quantity times `16 n T³`; the common denominator `16 n` belongs to the family `Fam`.

* `Tr` proves Theorem B# (`CondA`, `CondB`) on a box of `(d, z = e/d²)`; the inner variables are `(p, θ)`.
* `Ou`, `In` prove Theorem C on a box of `(d, z, s)`, `s = S - cap`; the inner variables are `(a, v, m)`.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace Cap

structure AF where
  c : Int
  g0 : Int
  g1 : Int
  g2 : Int
  g3 : Int
  g4 : Int
  g5 : Int
  r : Nat

namespace AF

def k (n : Int) : AF := ⟨n, 0, 0, 0, 0, 0, 0, 0⟩
def add (a b : AF) : AF :=
  ⟨a.c + b.c, a.g0 + b.g0, a.g1 + b.g1, a.g2 + b.g2, a.g3 + b.g3, a.g4 + b.g4, a.g5 + b.g5, a.r + b.r⟩
def sub (a b : AF) : AF :=
  ⟨a.c - b.c, a.g0 - b.g0, a.g1 - b.g1, a.g2 - b.g2, a.g3 - b.g3, a.g4 - b.g4, a.g5 - b.g5, a.r + b.r⟩
def sm (n : Int) (a : AF) : AF :=
  ⟨n * a.c, n * a.g0, n * a.g1, n * a.g2, n * a.g3, n * a.g4, n * a.g5, n.natAbs * a.r⟩
def rad (a : AF) : Nat :=
  a.g0.natAbs + a.g1.natAbs + a.g2.natAbs + a.g3.natAbs + a.g4.natAbs + a.g5.natAbs + a.r
def mul (a b : AF) : AF :=
  ⟨a.c * b.c, a.c * b.g0 + b.c * a.g0, a.c * b.g1 + b.c * a.g1, a.c * b.g2 + b.c * a.g2, a.c * b.g3 + b.c * a.g3,
    a.c * b.g4 + b.c * a.g4, a.c * b.g5 + b.c * a.g5, a.rad * b.rad + a.c.natAbs * b.r + b.c.natAbs * a.r⟩
/-- The enclosed number is `≥ 0`. -/
def pos (a : AF) : Bool := decide ((a.rad : Int) ≤ a.c)
/-- The enclosed number is `< 0`. -/
def neg (a : AF) : Bool := decide (a.c + (a.rad : Int) < 0)

def v0 (l h : Int) : AF := ⟨l + h, h - l, 0, 0, 0, 0, 0, 0⟩
def v1 (l h : Int) : AF := ⟨l + h, 0, h - l, 0, 0, 0, 0, 0⟩
def v2 (l h : Int) : AF := ⟨l + h, 0, 0, h - l, 0, 0, 0, 0⟩
def v3 (l h : Int) : AF := ⟨l + h, 0, 0, 0, h - l, 0, 0, 0⟩
def v4 (l h : Int) : AF := ⟨l + h, 0, 0, 0, 0, h - l, 0, 0⟩
def v5 (l h : Int) : AF := ⟨l + h, 0, 0, 0, 0, 0, h - l, 0⟩

end AF

open AF

/-- `T = 2²¹` and its powers. -/
def T : Int := 2097152
def T2 : Int := 4398046511104
def T3 : Int := 9223372036854775808
def T5 : Int := 40564819207303340847894502572032

/-- One cap: `16 n S ≥ A + B d + C d² + F e` at density at most `2 hM / (16 n)`; `cc = 16 n c`. `dM / (16 n)` is an upper bound for the
true missing mass minus the one computed from `S`. `hi` is the side `d ≥ 1/2`. -/
structure Fam where
  n : Int
  cc : Int
  hM : Int
  A : Int
  B : Int
  C : Int
  F : Int
  dM : Int
  hi : Bool

def Fam.ok (f : Fam) : Bool := decide (0 < f.n) && decide (6498 * f.cc = 6800 * f.n) && decide (0 ≤ f.dM)

def e3 (d z : AF) : AF := (d.mul d).mul z
def h1 (d : AF) : AF := (k T).sub d
def S3 (f : Fam) (d z s : AF) : AF :=
  ((k (f.A * T3)).add (sm (f.B * T2) d)).add
    ((sm (f.C * T) (d.mul d)).add ((sm f.F (e3 d z)).add (sm (16 * f.n * T2) s)))
def E3 (f : Fam) (d z s : AF) : AF := ((k (f.hM * T3)).sub (S3 f d z s)).add (sm (16 * f.n) (e3 d z))
def D3 (f : Fam) (d z s : AF) : AF := ((sm (16 * f.n * T) (d.mul (h1 d))).sub (S3 f d z s)).add (sm (32 * f.n) (e3 d z))

/-! ### Theorem B# -/

/-- `uu`, times `16 n T⁵`. -/
def U5 (f : Fam) (d z s p : AF) : AF :=
  ((k (f.cc * T5)).sub (sm (8 * f.n * T3) (p.mul (h1 d)))).add
    ((p.mul p).mul ((sm (16 * f.n * T) ((h1 d).mul (h1 d))).sub (E3 f d z s)))
/-- `tt`, times `16 n T⁵`. -/
def C5 (f : Fam) (d z p : AF) : AF :=
  (k (f.cc * T5)).sub ((p.mul ((k T).sub p)).mul ((k (f.hM * T3)).sub (sm (16 * f.n) (e3 d z))))
/-- `2e - 8e²/d²` or `e - 8e³/d⁴`, times `T⁵`. -/
def K5 (w : Bool) (d z : AF) : AF :=
  (d.mul d).mul (match w with
    | false => (sm (2 * T2) z).sub (sm (8 * T) (z.mul z))
    | true => (sm T2 z).sub (sm 8 ((z.mul z).mul z)))
/-- `1/2 - p h`, times `2 T²`. -/
def m2 (d p : AF) : AF := (k T2).sub (sm 2 (p.mul (h1 d)))

inductive Kd where
  | out | wa | wb | dn | en | s1
  | f (w : Bool) | r (w : Bool) | m (w : Bool)
  | u | g | w | t

/-- `md = true`: `CondA`; `md = false`: `CondB`. `s` is twice the shift of the cap. -/
def leaf (f : Fam) (md : Bool) (d z p q s : AF) : Kd → Bool
  | .out => md && neg (p.sub q)
  | .wa => neg (m2 d p)
  | .wb => neg (m2 d ((k T).sub p))
  | .dn => neg ((D3 f d z s).add (k (f.dM * T3)))
  | .en => neg (E3 f d z s)
  | .s1 => f.hi && pos (((S3 f d z s).sub (sm ((2 * f.hM - 2 * f.cc) * T2) d)).sub (sm (8 * f.n * T) (d.mul z)))
  | .f w => md && pos ((sm T ((((k T).sub q).mul (U5 f d z s p)).add
      (q.mul ((U5 f d z s ((k T).sub p)).add (sm T (((k T).sub p).mul (D3 f d z s))))))).sub
      (sm (16 * f.n) ((q.mul ((k T).sub q)).mul (K5 w d z))))
  | .r w => md && pos ((sm T2 (C5 f d z p)).sub (sm (16 * f.n) ((p.mul ((k T).sub q)).mul (K5 w d z))))
  | .m w => md && pos (((sm T2 (((k T).sub q).mul (C5 f d z p))).sub
      (sm (16 * f.n) ((((k T).sub q).mul (((k T).sub p).mul q)).mul (K5 w d z)))).sub
      (sm (f.n * T3) ((p.sub q).mul ((m2 d ((k T).sub p)).mul (m2 d ((k T).sub p))))))
  | .u => !md && pos (U5 f d z s p)
  | .g => !md && pos ((C5 f d z p).sub (sm f.n (p.mul ((m2 d ((k T).sub p)).mul (m2 d ((k T).sub p))))))
  | .w => !md && pos ((U5 f d z s ((k T).sub p)).sub
      (sm (f.n * T) ((m2 d ((k T).sub p)).mul (m2 d ((k T).sub p)))))
  | .t => !md && pos ((C5 f d z p).sub (sm (16 * f.n * T) (p.mul (e3 d z))))

/-- The plain split `C + g Z` has both sides `≤ c` for every `S` between the cap and the cap plus `s / 2²⁰`. -/
def s2ok (f : Fam) (d z : AF) (s : Nat) : Bool :=
  !f.hi && pos ((sm (4 * f.cc * T) ((h1 d).mul (h1 d))).sub (E3 f d z (k 0))) &&
  pos (((sm 4 (((h1 d).mul (h1 d)).mul (((k (f.cc * T3)).sub (sm (16 * f.n) (e3 d z))).sub
        (sm (8 * f.n * T) (((k T).sub (sm 2 d)).mul d))))).add
      (sm 2 ((((k T).sub (sm 2 d)).mul (h1 d)).mul (D3 f d z (k (2 * s)))))).sub
      ((((k T).sub (sm 2 d)).mul ((k T).sub (sm 2 d))).mul (E3 f d z (k (2 * s)))))

/-- Box tree: `nd, nz, np, nq` halve `d, z, p, θ`; `s2 s t` raises the cap by `s` for `t`. -/
inductive Tr where
  | lf (k : Kd)
  | nd (l r : Tr)
  | nz (l r : Tr)
  | np (l r : Tr)
  | nq (l r : Tr)
  | s2 (s : Nat) (t : Tr)

def chk (f : Fam) (md : Bool) : Tr → Int → Int → Int → Int → Int → Int → Int → Int → Nat → Bool
  | .lf x, dl, dh, zl, zh, pl, ph, ql, qh, s => leaf f md (v0 dl dh) (v1 zl zh) (v2 pl ph) (v3 ql qh) (k (2 * s)) x
  | .nd l r, dl, dh, zl, zh, pl, ph, ql, qh, s =>
    chk f md l dl ((dl + dh) / 2) zl zh pl ph ql qh s && chk f md r ((dl + dh) / 2) dh zl zh pl ph ql qh s
  | .nz l r, dl, dh, zl, zh, pl, ph, ql, qh, s =>
    chk f md l dl dh zl ((zl + zh) / 2) pl ph ql qh s && chk f md r dl dh ((zl + zh) / 2) zh pl ph ql qh s
  | .np l r, dl, dh, zl, zh, pl, ph, ql, qh, s =>
    chk f md l dl dh zl zh pl ((pl + ph) / 2) ql qh s && chk f md r dl dh zl zh ((pl + ph) / 2) ph ql qh s
  | .nq l r, dl, dh, zl, zh, pl, ph, ql, qh, s =>
    chk f md l dl dh zl zh pl ph ql ((ql + qh) / 2) s && chk f md r dl dh zl zh pl ph ((ql + qh) / 2) qh s
  | .s2 s' t, dl, dh, zl, zh, pl, ph, ql, qh, _ =>
    s2ok f (v0 dl dh) (v1 zl zh) s' && chk f md t dl dh zl zh pl ph ql qh s'

/-- Theorem B# closes every type with `d ∈ [dl, dh]`, `z ∈ [zl, zh]` (units `2⁻²⁰`) above the cap. -/
def checkB (f : Fam) (dl dh zl zh : Int) (a b : Tr) : Bool :=
  f.ok && chk f true a dl dh zl zh 0 1048576 0 1048576 0 && chk f false b dl dh zl zh 0 1048576 0 1048576 0

/-! ### Theorem C -/

inductive K6 where
  | dn | en | w | v | m | l | y1 | y2 | y3
  /-- The split: `p = P / T`, `θ = (t0 + ta (T a) + td (T d)) / (1024 T)`, `μ = 1/2 - p h - θ (d - a)`. -/
  | s (P t0 ta td : Int)

/-- Inner tree: `nd, nz, ns, na, nv, ny` halve `d, z, s, a, v, m`. -/
inductive In where
  | lf (k : K6)
  | nd (l r : In)
  | nz (l r : In)
  | ns (l r : In)
  | na (l r : In)
  | nv (l r : In)
  | ny (l r : In)

/-- Outer tree: `la l t` fixes `la = l / 2²⁰` in Lemma C. -/
inductive Ou where
  | nd (l r : Ou)
  | nz (l r : Ou)
  | ns (l r : Ou)
  | la (l : Int) (t : In)

/-- `sideA`, times `16 n 2²⁰ T⁵`; `mu`, `th` have scale `1024 T²`, `1024 T`. -/
def side (f : Fam) (d z s a v y mu th : AF) (P : Int) : AF :=
  ((((sm (16 * f.n * T) ((mu.mul v).mul th)).add (sm (16 * f.n) ((th.mul th).mul ((e3 d z).sub (sm T (a.mul v)))))).add
    (sm (8 * f.n * 1048576 * T) ((sm P (h1 d)).mul ((k T2).sub (sm (2 * P) (h1 d)))))).sub
    (sm (1024 * P) ((sm (16 * f.n * T) (mu.mul y)).add (th.mul ((D3 f d z s).sub (sm (16 * f.n * T) (a.mul y))))))).add
    (sm (1048576 * P * P) (E3 f d z s))

def th6 (d a : AF) (t0 ta td : Int) : AF := ((k t0).add (sm ta a)).add (sm td d)
def mu6 (d a th : AF) (P : Int) : AF :=
  ((k (512 * T2)).sub (sm (1024 * P) (h1 d))).sub (th.mul (d.sub a))

def am2 (d z : AF) : AF := sm 2 (d.mul z)

def leaf6 (f : Fam) (la : Int) (d z s a v y : AF) : K6 → Bool
  | .dn => neg (D3 f d z s)
  | .en => neg (E3 f d z s)
  | .w => neg ((e3 d z).sub (sm T (a.mul v)))
  | .v => neg ((d.sub a).sub v)
  | .m => neg (((sm T ((d.sub a).mul (d.sub a))).sub (sm 4 (e3 d z))).add (sm (4 * T) (a.mul v)))
  | .l => neg ((((sm T2 (a.mul v)).sub ((am2 d z).mul (am2 d z))).sub
      (((sm T a).sub (am2 d z)).mul ((sm T a).sub (am2 d z)))).add (sm (2 * la * T) ((sm T a).sub (am2 d z))))
  | .y1 => neg ((D3 f d z s).sub (sm (16 * f.n * T) (a.mul y)))
  | .y2 => neg (((sm (16 * f.n * T) ((d.sub a).mul (h1 d))).sub (D3 f d z s)).add (sm (16 * f.n * T) (a.mul y)))
  | .y3 => neg ((h1 d).sub y)
  | .s P t0 ta td =>
    decide (0 ≤ P) && decide (P ≤ T) && pos (th6 d a t0 ta td) && pos ((k (1024 * T)).sub (th6 d a t0 ta td)) &&
    pos (mu6 d a (th6 d a t0 ta td) P) && pos ((sm (1024 * T) a).sub (mu6 d a (th6 d a t0 ta td) P)) &&
    pos ((k (f.cc * 1048576 * T5)).sub (side f d z s a v y (mu6 d a (th6 d a t0 ta td) P) (th6 d a t0 ta td) P)) &&
    pos ((k (f.cc * 1048576 * T5)).sub (side f d z s a v y ((sm (1024 * T) a).sub (mu6 d a (th6 d a t0 ta td) P))
      ((k (1024 * T)).sub (th6 d a t0 ta td)) (T - P)))

def chkI (f : Fam) (la : Int) : In → Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → Bool
  | .lf x, dl, dh, zl, zh, sl, sh, al, ah, vl, vh, yl, yh =>
    leaf6 f la (v0 dl dh) (v1 zl zh) (v2 sl sh) (v3 al ah) (v4 vl vh) (v5 yl yh) x
  | .nd l r, dl, dh, zl, zh, sl, sh, al, ah, vl, vh, yl, yh =>
    chkI f la l dl ((dl + dh) / 2) zl zh sl sh al ah vl vh yl yh && chkI f la r ((dl + dh) / 2) dh zl zh sl sh al ah vl vh yl yh
  | .nz l r, dl, dh, zl, zh, sl, sh, al, ah, vl, vh, yl, yh =>
    chkI f la l dl dh zl ((zl + zh) / 2) sl sh al ah vl vh yl yh && chkI f la r dl dh ((zl + zh) / 2) zh sl sh al ah vl vh yl yh
  | .ns l r, dl, dh, zl, zh, sl, sh, al, ah, vl, vh, yl, yh =>
    chkI f la l dl dh zl zh sl ((sl + sh) / 2) al ah vl vh yl yh && chkI f la r dl dh zl zh ((sl + sh) / 2) sh al ah vl vh yl yh
  | .na l r, dl, dh, zl, zh, sl, sh, al, ah, vl, vh, yl, yh =>
    chkI f la l dl dh zl zh sl sh al ((al + ah) / 2) vl vh yl yh && chkI f la r dl dh zl zh sl sh ((al + ah) / 2) ah vl vh yl yh
  | .nv l r, dl, dh, zl, zh, sl, sh, al, ah, vl, vh, yl, yh =>
    chkI f la l dl dh zl zh sl sh al ah vl ((vl + vh) / 2) yl yh && chkI f la r dl dh zl zh sl sh al ah ((vl + vh) / 2) vh yl yh
  | .ny l r, dl, dh, zl, zh, sl, sh, al, ah, vl, vh, yl, yh =>
    chkI f la l dl dh zl zh sl sh al ah vl vh yl ((yl + yh) / 2) && chkI f la r dl dh zl zh sl sh al ah vl vh ((yl + yh) / 2) yh

def chkO (f : Fam) : Ou → Int → Int → Int → Int → Int → Int → Bool
  | .nd l r, dl, dh, zl, zh, sl, sh => chkO f l dl ((dl + dh) / 2) zl zh sl sh && chkO f r ((dl + dh) / 2) dh zl zh sl sh
  | .nz l r, dl, dh, zl, zh, sl, sh => chkO f l dl dh zl ((zl + zh) / 2) sl sh && chkO f r dl dh ((zl + zh) / 2) zh sl sh
  | .ns l r, dl, dh, zl, zh, sl, sh => chkO f l dl dh zl zh sl ((sl + sh) / 2) && chkO f r dl dh zl zh ((sl + sh) / 2) sh
  | .la l t, dl, dh, zl, zh, sl, sh =>
    pos (((k (2 * l * T)).add (sm 4 ((v0 dl dh).mul (v1 zl zh)))).sub (k 1)) &&
    chkI f l t dl dh zl zh sl sh 0 dh 0 dh 0 (1048576 - dl)

/-- Theorem C closes every type of the box above the cap. `top`: beyond `S = cap + sm / 2²⁰` there is no type. -/
def checkC (f : Fam) (dl dh zl zh sm : Int) (t : Ou) : Bool :=
  f.ok && decide (0 < dl) && decide (0 < zl) && decide (0 ≤ sm) &&
  pos (D3 f (v0 dl dh) (v1 zl zh) (k 0)) &&
  (neg (D3 f (v0 dl dh) (v1 zl zh) (k (2 * sm))) || neg (E3 f (v0 dl dh) (v1 zl zh) (k (2 * sm)))) &&
  chkO f t dl dh zl zh 0 sm

end Cap
end DenseHalfK4Free
