module

public import H0Region.CellDefs

/-! # Executable leaf check and split tree (core Lean only) -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

def con : Con Dy where
  cL := ⟨1123644875, 34⟩
  cH := ⟨1123644876, 34⟩
  FL := ⟨199612207, 34⟩
  FH := ⟨199612208, 34⟩
  hf := ⟨1, 1⟩

section
local notation:max "#" n:max => ((n : Nat) : Dy)
open Dy

/-- Evaluate to a literal once, then continue. -/
def fnat {β : Type} (n : Nat) (f : Nat → β) : β := match n with
  | 0 => f 0
  | m + 1 => f (Nat.succ m)
def force {β : Type} (a : Dy) (f : Dy → β) : β := match a with
  | ⟨.ofNat n, e⟩ => fnat n fun n' => fnat e fun e' => f ⟨.ofNat n', e'⟩
  | ⟨.negSucc n, e⟩ => fnat n fun n' => fnat e fun e' => f ⟨.negSucc n', e'⟩

/-- Untrusted parameters of a leaf: every inequality they must satisfy is tested by `fm1` ... `fm6`. -/
def mkPar (r : Row Dy) (c : Box Dy) (T : Nat) (w l P pb ka x mu1 mu2 : Dy) (K : Par Dy → Bool) : Bool :=
  force (con.hf) fun hf =>
  force (c.h0 - hf) fun vl =>
  force (c.h1 - hf) fun vh =>
  force (#1 - c.h0) fun t1 =>
  force (#1 - c.h1) fun t0 =>
  force (min r.A1 (c.h1 + c.j1) - hf) fun v0m =>
  force (max r.qa c.b0) fun ml =>
  force (max c.b0 (r.qa - divU (#2 * c.j1) #3)) fun nl =>
  force (v0m - ml) fun s =>
  force (v0m + c.h1 - ml - nl) fun s' =>
  force (min c.d1 (up (r.dl + max (c.j0 * s') (c.j1 * s')))) fun Db =>
  force (min (up (r.dl + max (c.j0 * s) (c.j1 * s))) Db) fun DH =>
  force (min c.g1 (min (r.u - hf * (c.j0 * (c.b0 + r.qa))) (r.u - c.j0 * c.b0))) fun Eb0 =>
  force (max (max vl (c.h0 - c.b1)) (if ble c.j0 #0 then vl else c.h0 - divU r.u c.j0)) fun g =>
  force (dn (c.j0 * g)) fun DJl =>
  force (min Db (up (c.j1 * (c.h1 - nl)))) fun DJh =>
  force (divU #2 vl) fun phi =>
  force (divU #9 (#2 * (c.h0 * c.h0))) fun psi =>
  force (#2 * phi - psi) fun dph =>
  force (up (hf * (DH * (dph * (l * l))))) fun eS =>
  force (up (hf * (DH * (#2 * phi - dph * (#2 * l - l * l))))) fun eB =>
  force (r.qa - c.j1) fun n0 =>
  force (max n0 (hf - #2 * DH)) fun ns =>
  force (max (max (divU DH (n0 * (c.h0 - n0))) (divU DH (ns * (c.h0 - ns)))) (divU (hf - ns) (c.h0 - ns))) fun rA =>
  force (divU (min (divU DH n0) (hf - c.b0)) g) fun rB' =>
  force (max #0 (if ble rA #1 then min rA rB' else rB')) fun rho =>
  force (rho + divU c.j1 (#3 * g)) fun eJ =>
  force (divD vl c.h0) fun vr0 =>
  force (divU vh c.h1) fun vr1 =>
  force (dn (con.cL - t0 * vh)) fun eL =>
  force (up (con.cH - t1 * vl)) fun eH =>
  force (max #0 (max eS (max eB eJ) - vr0)) fun df =>
  force (dn (eL - Db * df - vr1 * vr1 * Eb0)) fun el0 =>
  force (min Eb0 (divU (r.qb * t1 * Db) el0)) fun Eb =>
  force (dn (eL - Db * df - vr1 * vr1 * Eb)) fun elo =>
  force (max (max c.d0 DJl) (divD (c.g0 * elo) (r.qb * t1))) fun dlo =>
  force (c.h0 * c.h0) fun h00 =>
  force (#4 * (c.h1 * c.h1)) fun h11 =>
  force (dn (#4 * h00 * con.FL - Eb * (#1 + #4 * con.FH))) fun cp =>
  force (#2 * c.h0 - Db) fun hp =>
  force (up (h11 * eS + c.h1)) fun lS =>
  force (up (h11 * eB + c.h1)) fun lB =>
  force (up (h11 * eJ + c.h1)) fun lJ =>
  force (max dlo (min Db (divD P pb))) fun Ds =>
  force (cp + (hp - h11 * pb) * dlo) fun z1 =>
  force (cp + (hp - h11 * pb) * Ds) fun z2 =>
  force (cp - h11 * P + hp * Ds) fun z3 =>
  force (cp - h11 * P + hp * Db) fun z4 =>
  let gg := fun (k : Dy) =>
    let kk := k * k
    let a := max (divU (kk * Ds) (#4 * z3)) (divU (kk * Db) (#4 * z4))
    if ble Ds dlo then a else max a (max (divU (kk * dlo) (#4 * z1)) (divU (kk * Ds) (#4 * z2)))
  force (gg lS) fun gS =>
  force (gg lB) fun gB =>
  force (gg lJ) fun gJ =>
  force (#4 * (h00 - Eb)) fun K0 =>
  force (#2 * eS + divU (#4 * gS + Db) K0) fun piS =>
  force (#2 * eB + divU (#4 * gB + Db) K0) fun piB =>
  force (#2 * eJ + divU (#4 * gJ + Db) K0) fun piJ =>
  force (divD (#2 * elo) t1) fun al =>
  force (divU (w * (#2 * Eb) * #23) (#8 * (al * al) * #T)) fun nu =>
  force (w - divU (w * w * (r.qb * Db) * #23) (#16 * (al * al) * #T * ka)) fun w0 =>
  force (divU (#2 * w * (#1 + nu)) t0) fun om =>
  force (min r.qb (divU (#6 * Eb) c.h0)) fun rB =>
  force (min r.qb (divU (#2 * Eb) g)) fun rJ =>
  force (divD (#8 * #T) (t1 * t1 * #23)) fun s0 =>
  force (divU (#8 * #T) (t0 * t0 * #23)) fun s1 =>
  force (up (hf * hf * (t1 * t1))) fun eh =>
  force (max elo (min eh (divD (#2 - s0 * eL) (#2 * s0)))) fun m =>
  let sl := fun (e : Dy) => s0 * (#2 * m * e - m * m) + s0 * eL * e - #2 * e
  let su := fun (e o : Dy) => s1 * (e * e + e * o + o * o) - #2 * (e + o)
  force (#89 * (#23 - #T)) fun k89 =>
  force (dn (con.FL + vl * vl + s0 * (eL * eL) - #2 * eH + divD (k89 * (t0 * t0)) #2300 + min (sl elo) (sl eh))) fun Slo =>
  force (up (con.FH + vh * vh + divU (k89 * (t1 * t1)) #2300
    + max (max (su elo eL) (su elo eH)) (max (su eH eL) (su eH eH)))) fun Shi =>
  force (up (eH + Db * vr1)) fun eh2 =>
  force (max #0 (max (piS + om * r.qb) (max (piB + om * rB) (piJ + om * rJ)) - #1)) fun bn =>
  force (max #0 (#1 - w0)) fun bw =>
  K {
    v0m := v0m, ml := ml, nl := nl, DH := DH, Db := Db, Eb0 := Eb0, Eb := Eb, g := g, DJl := DJl, DJh := DJh, phi := phi,
    psi := psi, l := l, eS := eS, eB := eB, eJ := eJ, rho := rho, ns := ns, vr0 := vr0, vr1 := vr1, eL := eL, eH := eH,
    df := df, el0 := el0, elo := elo, cp := cp, hp := hp, lS := lS, lB := lB, lJ := lJ, gS := gS, gB := gB, gJ := gJ,
    piS := piS, piB := piB, piJ := piJ, P := P, pb := pb, dlo := dlo, Ds := Ds, al := al, ka := ka, nu := nu, w := w,
    w0 := w0, om := om, rB := rB, rJ := rJ, s0 := s0, s1 := s1, m := m, eh := eh, Slo := Slo, Shi := Shi, eh2 := eh2,
    bn := bn, bw := bw, x := x, mu1 := mu1, mu2 := mu2 }

/-- `(1 - h)² Xf` at `e = eo h`, times the scale below; coefficients of `1, h, h², ...`. -/
def polyX : Nat → List Int
  | 14 => [426773712716896, -3652311757111371, 12944246293863540, -24321890523801870, 25559056691122140,
      -14246709890787351, 3291910192748016]
  | 23 => [65475735424, -554991047964, 1948655966004, -3628931467779, 3781877366268, -2092083282189, 480150261486]
  | _ => []
def scX : Nat → Nat
  | 14 => 788818286727000
  | 23 => 68592894498
  | _ => 0

def zipAdd : List Dy → List Dy → List Dy
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: zipAdd p q
/-- Coefficients of `p (a + s)`. -/
def shift (a : Dy) : List Dy → List Dy
  | [] => []
  | b :: p => let q := shift a p; zipAdd [b] (zipAdd (q.map (a * ·)) (#0 :: q))
/-- Nonpositive lower bound on `[0, w]`. -/
def lowP (w : Dy) : List Dy → Dy
  | [] => #0
  | b :: p => min b #0 + w * lowP w p

/-- `x ≤ Xf (T/23) h (eo h)` for all `h` in `[h0, h1]`. -/
def xOK (T : Nat) (h0 h1 x : Dy) : Bool :=
  if Nat.beq T 7 then ble x #0 && ble (#1000 * h1) #578 else
  (Nat.beq T 14 || Nat.beq T 23) &&
  match shift h0 (zipAdd ((polyX T).map fun n => ⟨n, 0⟩) [#0 - #(scX T) * x, #2 * #(scX T) * x, #0 - #(scX T) * x]) with
  | [] => false
  | b :: p => ble #0 (b + (h1 - h0) * lowP (h1 - h0) p)

/-- The first tests already leave no room. -/
def vac1 (c : Box Dy) (p : Par Dy) : Fm Dy := .or (.lt p.DH #0) <| .or (.lt p.Db c.d0) <| .or (.lt p.Db p.DJl) (.lt p.Eb0 c.g0)
def vac2 (c : Box Dy) (p : Par Dy) : Fm Dy := .or (.lt p.Eb c.g0) (.lt p.Db p.dlo)
end

def leafChk (r : Row Dy) (c : Box Dy) (T : Nat) (p : Par Dy) : Bool :=
  (fm1 con r c p).chk && ((vac1 c p).chk || ((fm2 con r c p).chk && ((vac2 c p).chk ||
    ((fm3 con r c p).chk && (fm4 con r c T p).chk && (fm5 con c T p).chk && (fm6 r c p).chk && xOK T c.h0 c.h1 p.x))))

/-- Split tree. Numbers have unit `2^-20`, `x` has unit `2^-34`. `node i m`: coordinate `h, j, D, N/j, E` cut at `m`. -/
inductive Tree where
  | emp
  | leaf (T w l P pb ka : Nat) (x : Int) (mu1 mu2 : Nat)
  | node (i m : Nat) (a b : Tree)

def q20 (n : Nat) : Dy := ⟨.ofNat n, 20⟩

def chk (r : Row Dy) : Tree → Box Dy → Bool
  | .emp, c => (fmE r c).chk
  | .leaf T w l P pb ka x mu1 mu2, c =>
    force c.h0 fun h0 => force c.h1 fun h1 => force c.j0 fun j0 => force c.j1 fun j1 => force c.d0 fun d0 =>
    force c.d1 fun d1 => force c.b0 fun b0 => force c.b1 fun b1 => force c.g0 fun g0 => force c.g1 fun g1 =>
    mkPar r ⟨h0, h1, j0, j1, d0, d1, b0, b1, g0, g1⟩ T (q20 w) (q20 l) (q20 P) (q20 pb) (q20 ka) ⟨x, 34⟩ (q20 mu1) (q20 mu2)
      fun p => leafChk r ⟨h0, h1, j0, j1, d0, d1, b0, b1, g0, g1⟩ T p
  | .node 0 m a b, c => chk r a { c with h1 := q20 m } && chk r b { c with h0 := q20 m }
  | .node 1 m a b, c => chk r a { c with j1 := q20 m } && chk r b { c with j0 := q20 m }
  | .node 2 m a b, c => chk r a { c with d1 := q20 m } && chk r b { c with d0 := q20 m }
  | .node 3 m a b, c => chk r a { c with b1 := q20 m } && chk r b { c with b0 := q20 m }
  | .node _ m a b, c => chk r a { c with g1 := q20 m } && chk r b { c with g0 := q20 m }

end DenseHalfK4Free.H0R.Cell
