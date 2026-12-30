module

/-! # Leaf test for one cell, written once for every number type (core Lean only)
The kernel runs it on dyadic numbers, the soundness proof reads the same formula over `ℝ`. Parameters are untrusted. -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

/-- Dyadic number `n / 2^e`. -/
structure Dy where
  n : Int
  e : Nat

namespace Dy
/-- `n * 2^k`, by cases so that the kernel only sees accelerated `Nat` operations. -/
def sh (n : Int) (k : Nat) : Int := match n with
  | .ofNat m => .ofNat (Nat.mul m (Nat.pow 2 k))
  | .negSucc m => Int.negSucc (Nat.pred (Nat.mul (Nat.succ m) (Nat.pow 2 k)))
def leI (a b : Int) : Bool := match a, b with
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m
def add (a b : Dy) : Dy := match a, b with
  | ⟨n, e⟩, ⟨m, f⟩ => match Nat.ble e f with
    | true => ⟨Int.add (sh n (Nat.sub f e)) m, f⟩
    | false => ⟨Int.add n (sh m (Nat.sub e f)), e⟩
def neg (a : Dy) : Dy := match a with | ⟨n, e⟩ => ⟨Int.neg n, e⟩
def mul (a b : Dy) : Dy := match a, b with | ⟨n, e⟩, ⟨m, f⟩ => ⟨Int.mul n m, Nat.add e f⟩
def ble (a b : Dy) : Bool := match a, b with | ⟨n, e⟩, ⟨m, f⟩ => leI (sh n f) (sh m e)
instance : Add Dy := ⟨add⟩
instance : Sub Dy := ⟨fun a b => add a (neg b)⟩
instance : Mul Dy := ⟨mul⟩
instance : NatCast Dy := ⟨fun n => ⟨.ofNat n, 0⟩⟩
def mn (a b : Dy) : Dy := match ble a b with | true => a | false => b
def mx (a b : Dy) : Dy := match ble a b with | true => b | false => a
instance : Min Dy := ⟨mn⟩
instance : Max Dy := ⟨mx⟩
/-- Precision of the untrusted roundings. -/
def pr : Nat := 34
/-- Floor and ceiling division by a positive natural number. -/
def fl (n : Int) (d : Nat) : Int := match n with
  | .ofNat m => .ofNat (Nat.div m d)
  | .negSucc m => .negSucc (Nat.div m d)
def ce (n : Int) (d : Nat) : Int := Int.neg (fl (Int.neg n) d)
/-- Round down / up to `pr` bits. -/
def dn (a : Dy) : Dy := match a with
  | ⟨n, e⟩ => match Nat.ble e pr with
    | true => a
    | false => ⟨fl n (Nat.pow 2 (Nat.sub e pr)), pr⟩
def up (a : Dy) : Dy := match a with
  | ⟨n, e⟩ => match Nat.ble e pr with
    | true => a
    | false => ⟨ce n (Nat.pow 2 (Nat.sub e pr)), pr⟩
/-- Quotient rounded down / up (`b > 0`). -/
def divD (a b : Dy) : Dy := match a, b with
  | ⟨n, e⟩, ⟨m, f⟩ => ⟨fl (sh n (Nat.add pr f)) (Int.toNat (sh m e)), pr⟩
def divU (a b : Dy) : Dy := match a, b with
  | ⟨n, e⟩, ⟨m, f⟩ => ⟨ce (sh n (Nat.add pr f)) (Int.toNat (sh m e)), pr⟩
end Dy

/-- Formulas over a number type. -/
inductive Fm (α : Type) where
  | le (a b : α)
  | lt (a b : α)
  | and (p q : Fm α)
  | or (p q : Fm α)

def Fm.chk : Fm Dy → Bool
  | .le a b => Dy.ble a b
  | .lt a b => match Dy.ble b a with | true => false | false => true
  | .and p q => match p.chk with | true => q.chk | false => false
  | .or p q => match p.chk with | true => true | false => q.chk

/-- Bounds for `425/6498`, `F = 850/3249 - 1/4`, and one half. -/
structure Con (α : Type) where
  (cL cH FL FH hf : α)
/-- `λ ∈ [A0, A1]`, `D0 ≤ dl`, `u ≤ u`, `q ∈ [qa, qb]`. -/
structure Row (α : Type) where
  (A0 A1 dl u qa qb : α)
/-- `h`, `j`, `D`, `N / j`, `E`. -/
structure Box (α : Type) where
  (h0 h1 j0 j1 d0 d1 b0 b1 g0 g1 : α)
structure Par (α : Type) where
  (v0m ml nl DH Db Eb0 Eb g DJl DJh phi psi l eS eB eJ rho ns vr0 vr1 eL eH df el0 elo : α)
  (cp hp lS lB lJ gS gB gJ piS piB piJ P pb dlo Ds al ka nu w w0 om rB rJ s0 s1 m eh Slo Shi eh2 bn bw x mu1 mu2 : α)

section
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α] [Min α] [Max α]

local notation:max "#" n:max => ((n : Nat) : α)

def fm1 (K : Con α) (r : Row α) (c : Box α) (p : Par α) : Fm α :=
  .and (.lt K.hf c.h0) <| .and (.le (#4 * c.h1) #3) <| .and (.lt c.j1 r.qa) <| .and (.le #0 c.j0) <|
  .and (.or (.le r.A1 (p.v0m + K.hf)) (.le (c.h1 + c.j1) (p.v0m + K.hf))) <|
  .and (.or (.le p.ml r.qa) (.le p.ml c.b0)) <|
  .and (.or (.le p.nl c.b0) (.le (#3 * p.nl + #2 * c.j1) (#3 * r.qa))) <| .and (.le p.nl c.h1) <|
  .and (.or (.le c.d1 p.Db) (.and (.le (r.dl + c.j0 * (p.v0m + c.h1 - p.ml - p.nl)) p.Db)
    (.le (r.dl + c.j1 * (p.v0m + c.h1 - p.ml - p.nl)) p.Db))) <|
  .and (.or (.le p.Db p.DH) (.and (.le (r.dl + c.j0 * (p.v0m - p.ml)) p.DH) (.le (r.dl + c.j1 * (p.v0m - p.ml)) p.DH))) <|
  .and (.or (.le c.g1 p.Eb0) (.or (.le (#2 * r.u) (#2 * p.Eb0 + c.j0 * (c.b0 + r.qa))) (.le r.u (p.Eb0 + c.j0 * c.b0)))) <|
  .and (.lt #0 p.g) <|
  .and (.or (.le (p.g + K.hf) c.h0) (.or (.le (p.g + c.b1) c.h0) (.and (.lt #0 c.j0) (.le (p.g * c.j0 + r.u) (c.h0 * c.j0))))) <|
  .and (.le p.DJl (c.j0 * p.g)) <| .and (.or (.le (c.j1 * (c.h1 - p.nl)) p.DJh) (.le p.Db p.DJh)) <|
  .and (.le #2 (p.phi * (c.h0 - K.hf))) <| .and (.le #9 (p.psi * (#2 * (c.h0 * c.h0)))) <| .and (.le p.psi (#2 * p.phi)) <|
  .and (.le (p.DH * ((#2 * p.phi - p.psi) * (p.l * p.l))) (#2 * p.eS)) <|
  .and (.le (p.DH * (#2 * p.phi - (#2 * p.phi - p.psi) * (#2 * p.l - p.l * p.l))) (#2 * p.eB)) <|
  .and (.le #0 p.rho) <| .and (.le c.j1 (#3 * ((p.eJ - p.rho) * p.g))) <|
  .or (.le p.DH (p.rho * (p.g * (r.qa - c.j1)))) <| .or (.le (K.hf - c.b0) (p.rho * p.g)) <|
  .and (.le p.rho #1) <| .and (.le (K.hf - p.ns) (p.rho * (c.h0 - p.ns))) <|
  .and (.le p.DH (p.rho * ((r.qa - c.j1) * (c.h0 - (r.qa - c.j1))))) (.le p.DH (p.rho * (p.ns * (c.h0 - p.ns))))

def fm2 (K : Con α) (r : Row α) (c : Box α) (p : Par α) : Fm α :=
  .and (.le #0 p.vr0) <| .and (.le p.vr0 #1) <| .and (.le (p.vr0 * c.h0 + K.hf) c.h0) <| .and (.le p.vr1 #1) <|
  .and (.le c.h1 (p.vr1 * c.h1 + K.hf)) <|
  .and (.le (p.eL + (#1 - c.h1) * (c.h1 - K.hf)) K.cL) <| .and (.le K.cH (p.eH + (#1 - c.h0) * (c.h0 - K.hf))) <|
  .and (.le #0 p.df) <| .and (.le p.eS (p.df + p.vr0)) <| .and (.le p.eB (p.df + p.vr0)) <| .and (.le p.eJ (p.df + p.vr0)) <|
  .and (.lt #0 p.el0) <| .and (.le (p.el0 + p.Db * p.df + p.vr1 * p.vr1 * p.Eb0) p.eL) <|
  .and (.or (.le p.Eb0 p.Eb) (.le (r.qb * (#1 - c.h0) * p.Db) (p.Eb * p.el0))) <|
  .and (.lt #0 p.elo) <| .and (.le (p.elo + p.Db * p.df + p.vr1 * p.vr1 * p.Eb) p.eL) <|
  .and (.or (.le p.dlo c.d0) (.or (.le p.dlo p.DJl) (.le (p.dlo * (r.qb * (#1 - c.h0))) (c.g0 * p.elo)))) <|
  .and (.le (p.eH + p.Db * p.vr1) p.eh2) <|
  .and (.or (.le r.qb p.rB) (.le (#6 * p.Eb) (p.rB * c.h0))) (.or (.le r.qb p.rJ) (.le (#2 * p.Eb) (p.rJ * p.g)))

/-- `z > 0` and `λ_i² D ≤ 4 γ_i z` for the three classes. -/
def tz (p : Par α) (z D : α) : Fm α :=
  .and (.lt #0 z) <| .and (.le (p.lS * p.lS * D) (#4 * p.gS * z)) <| .and (.le (p.lB * p.lB * D) (#4 * p.gB * z))
    (.le (p.lJ * p.lJ * D) (#4 * p.gJ * z))

def fm3 (K : Con α) (_r : Row α) (c : Box α) (p : Par α) : Fm α :=
  .and (.lt p.Eb (c.h0 * c.h0)) <|
  .and (.le (p.cp + p.Eb * (#1 + #4 * K.FH)) (#4 * (c.h0 * c.h0) * K.FL)) <| .and (.le #0 K.FL) <|
  .and (.le (p.hp + p.Db) (#2 * c.h0)) <|
  .and (.le (#4 * (c.h1 * c.h1) * p.eS + c.h1) p.lS) <| .and (.le (#4 * (c.h1 * c.h1) * p.eB + c.h1) p.lB) <|
  .and (.le (#4 * (c.h1 * c.h1) * p.eJ + c.h1) p.lJ) <|
  .and (.le #0 p.gS) <| .and (.le #0 p.gB) <| .and (.le #0 p.gJ) <|
  .and (.le (#4 * p.gS + p.Db) (#4 * (c.h0 * c.h0 - p.Eb) * (p.piS - #2 * p.eS))) <|
  .and (.le (#4 * p.gB + p.Db) (#4 * (c.h0 * c.h0 - p.Eb) * (p.piB - #2 * p.eB))) <|
  .and (.le (#4 * p.gJ + p.Db) (#4 * (c.h0 * c.h0 - p.Eb) * (p.piJ - #2 * p.eJ))) <|
  .and (.le p.piS p.pb) <| .and (.le p.piB p.pb) <| .and (.le p.piJ p.pb) <|
  .and (.or (.le (p.pb * p.Db) p.P) (.and (.le (p.piS * p.DH + p.piJ * p.DJh) p.P) (.le (p.piB * p.DH + p.piJ * p.DJh) p.P))) <|
  .and (.or (.le p.Ds p.dlo) (.and
      (tz p (p.cp + (p.hp - #4 * (c.h1 * c.h1) * p.pb) * p.dlo) p.dlo)
      (tz p (p.cp + (p.hp - #4 * (c.h1 * c.h1) * p.pb) * p.Ds) p.Ds))) <|
  .and (tz p (p.cp - #4 * (c.h1 * c.h1) * p.P + p.hp * p.Ds) p.Ds)
    (tz p (p.cp - #4 * (c.h1 * c.h1) * p.P + p.hp * p.Db) p.Db)

/-- `th = T / 23`. -/
def fm4 (_K : Con α) (r : Row α) (c : Box α) (T : Nat) (p : Par α) : Fm α :=
  .and (.lt #0 p.al) <| .and (.le (p.al * (#1 - c.h0)) (#2 * p.elo)) <| .and (.lt #0 p.ka) <| .and (.lt p.ka (#2 * p.al)) <|
  .and (.le ((#4 * p.ka + (#1 - c.h0)) * p.al) (#5 * (p.al * p.al) + p.ka * p.ka)) <|
  .and (.le (#4 * p.ka + (#1 - c.h0)) (#10 * p.al)) <|
  .and (.le #0 p.w0) <| .and (.le p.w0 p.w) <| .and (.le #0 p.nu) <|
  .and (.le (p.w * (#2 * p.Eb) * #23) (p.nu * (#8 * (p.al * p.al) * #T))) <|
  .and (.le (p.w * p.w * (r.qb * p.Db) * #23) ((p.w - p.w0) * (#16 * (p.al * p.al) * #T * p.ka))) <|
  .le (#2 * p.w * (#1 + p.nu)) (p.om * (#1 - c.h1))

/-- Lower bound of the chord slope along one end `e`, and upper bound at one corner. Scale 2300. -/
def slL (K : Con α) (c : Box α) (T : Nat) (p : Par α) (e : α) : Fm α :=
  .le (#2300 * (p.Slo + #2 * p.eH + #2 * e))
    (#2300 * (K.FL + (c.h0 - K.hf) * (c.h0 - K.hf) + p.s0 * (p.eL * p.eL) + p.s0 * (#2 * p.m * e - p.m * p.m) + p.s0 * p.eL * e)
      + (#89 * (#23 - #T)) * ((#1 - c.h1) * (#1 - c.h1)))
def slU (K : Con α) (c : Box α) (T : Nat) (p : Par α) (e o : α) : Fm α :=
  .le (#2300 * (K.FH + (c.h1 - K.hf) * (c.h1 - K.hf) + p.s1 * (e * e + e * o + o * o))
      + (#89 * (#23 - #T)) * ((#1 - c.h0) * (#1 - c.h0))) (#2300 * (p.Shi + #2 * (e + o)))

def fm5 (K : Con α) (c : Box α) (T : Nat) (p : Par α) : Fm α :=
  .and (.le #0 p.s0) <| .and (.le (p.s0 * ((#1 - c.h0) * (#1 - c.h0)) * #23) (#8 * #T)) <|
  .and (.le (#8 * #T) (p.s1 * ((#1 - c.h1) * (#1 - c.h1)) * #23)) <|
  .and (.le ((#1 - c.h0) * (#1 - c.h0)) (#4 * p.eh)) <| .and (.le #0 p.eL) <|
  .and (slL K c T p p.elo) <| .and (slL K c T p p.eh) <|
  .and (slU K c T p p.elo p.eL) <| .and (slU K c T p p.elo p.eH) <| .and (slU K c T p p.eH p.eL) <|
  .and (slU K c T p p.eH p.eH) <| .and (.le p.Slo p.Shi) (.le #0 p.Slo)

/-- Value of the final linear form for one slope `S` and one multiplier `μ` of `D ≥ dlo`. -/
def fin (r : Row α) (c : Box α) (p : Par α) (S mu : α) : Fm α :=
  let a := fun (e pi rr : α) =>
    S * (p.vr0 - e) + min (p.elo * (#1 - pi - p.om * rr)) (p.eh2 * (#1 - pi - p.om * rr)) - mu
  let z := min ((p.w0 - #1) * p.elo) ((p.w0 - #1) * p.eh2) - S * (p.vr1 * p.vr1)
  .and (.le #0 mu) <|
  .le #0 (p.x + min (z * c.g0) (z * p.Eb) + mu * p.dlo
    + min #0 (min (a p.eS p.piS r.qb) (a p.eB p.piB p.rB)) * p.DH
    + min (a p.eJ p.piJ p.rJ * p.DJl) (a p.eJ p.piJ p.rJ * p.DJh))

def fm6 (r : Row α) (c : Box α) (p : Par α) : Fm α :=
  .and (.le #0 p.om) <| .and (.le #0 p.bn) <| .and (.le #0 p.bw) <| .and (.le (#1 - p.w0) p.bw) <|
  .and (.le (p.piS + p.om * r.qb) (#1 + p.bn)) <| .and (.le (p.piB + p.om * p.rB) (#1 + p.bn)) <|
  .and (.le (p.piJ + p.om * p.rJ) (#1 + p.bn)) <| .and (.le (p.bn * p.Db + p.bw * p.Eb) p.Slo) <|
  .and (fin r c p p.Slo p.mu1) (fin r c p p.Shi p.mu2)

/-- The cell contains no graph. -/
def fmE (r : Row α) (c : Box α) : Fm α :=
  .or (.lt (c.h1 + c.j1) r.A0) <| .or (.lt r.A1 (c.h0 + c.j0)) <|
  .or (.lt (#3 * c.b1 + #2 * c.j1) (#3 * r.qa)) <| .or (.and (.le #0 c.j0) (.lt (#2 * r.u) (c.j0 * (r.qa + c.b0)))) <|
  .and (.le #0 c.j0) (.lt r.u (c.j0 * c.b0))
end

end DenseHalfK4Free.H0R.Cell
