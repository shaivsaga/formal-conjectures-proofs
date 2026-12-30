module

public import DHK4.Shoulder.Sound3
public import DHK4.Shoulder.Flo4

/-! Checker, version 4: version 3 plus the sharper floor `floOK4` and a sign leaf with multiplier
terms for the exact floor `N ≥ 0` and the exact budget `Δ ≥ 0` (both multi-affine in the cell). -/

@[expose] public section

namespace DHK4.Shoulder

namespace Z1

def nonneg (P : Z1) : Bool :=
  decide (0 ≤ P.a) && decide (0 ≤ P.a + P.b) && decide (0 ≤ P.a + P.c) &&
    decide (0 ≤ P.a + P.b + P.c)

theorem nonneg_ev {P : Z1} (h : P.nonneg = true) {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v)
    (hv1 : v ≤ 1) : 0 ≤ P.ev u v := by
  simp only [nonneg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1' : (0 : ℝ) ≤ P.a := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ P.a + P.b := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ P.a + P.c := by exact_mod_cast h3
  have h4' : (0 : ℝ) ≤ P.a + P.b + P.c := by exact_mod_cast h4
  have e : P.ev u v = (1 - u) * (1 - v) * P.a + u * (1 - v) * (P.a + P.b) +
      (1 - u) * v * (P.a + P.c) + u * v * (P.a + P.b + P.c) := by unfold ev; ring
  rw [e]
  have a := sub_nonneg.mpr hu1
  have b := sub_nonneg.mpr hv1
  positivity

end Z1

/-- `P - k L Q`. -/
def Z4.subl (P : Z4) (k : ℤ) (L : Z1) (Q : Z2) : Z4 :=
  ⟨P.c00 - k * (L.a * Q.c00),
   P.c10 - k * (L.a * Q.c10 + L.b * Q.c00),
   P.c01 - k * (L.a * Q.c01 + L.c * Q.c00),
   P.c20 - k * (L.a * Q.c20 + L.b * Q.c10),
   P.c11 - k * (L.a * Q.c11 + L.b * Q.c01 + L.c * Q.c10),
   P.c02 - k * (L.a * Q.c02 + L.c * Q.c01),
   P.c30 - k * (L.b * Q.c20),
   P.c21 - k * (L.b * Q.c11 + L.c * Q.c20),
   P.c12 - k * (L.b * Q.c02 + L.c * Q.c11),
   P.c03 - k * (L.c * Q.c02), P.c40, P.c31, P.c22, P.c13, P.c04⟩

theorem Z4.subl_ev (P : Z4) (k : ℤ) (L : Z1) (Q : Z2) (u v : ℝ) :
    (P.subl k L Q).ev u v = P.ev u v - k * (L.ev u v * Q.ev u v) := by
  unfold subl ev Z1.ev Z2.ev; push_cast; ring

/-- Multipliers over `10^6`: `na, ka` for the first test, `nb, kb` for the second. -/
structure MP where
  na : Z1
  ka : ℤ
  nb : Z1
  kb : Z1

namespace SP

variable (I : IC) (S : SP) (m : MP)

def corn4 : List (ℤ × ℤ × ℤ × ℤ) :=
  let t0 := 1000000 - I.h1
  let t1 := 1000000 - I.h0
  [(I.e0, t0, I.G0, I.w0), (I.e0, t0, I.G1, I.w0), (I.e0, t1, I.G0, I.w0), (I.e0, t1, I.G1, I.w0),
    (I.e1, t0, I.G0, I.w0), (I.e1, t0, I.G1, I.w0), (I.e1, t1, I.G0, I.w0), (I.e1, t1, I.G1, I.w0),
    (I.e0, t0, I.G0, I.w1), (I.e0, t0, I.G1, I.w1), (I.e0, t1, I.G0, I.w1), (I.e0, t1, I.G1, I.w1),
    (I.e1, t0, I.G0, I.w1), (I.e1, t0, I.G1, I.w1), (I.e1, t1, I.G0, I.w1), (I.e1, t1, I.G1, I.w1)]

/-- First test form at a corner with its own `w`, over `10^24`. -/
def aZw (e t G w : ℤ) : Z2 :=
  let cw := 2 * S.al * 1000000 + S.mu * (I.h0 - 500000 + S.s) - 2 * S.th * S.pl
  let R := (e + G) * 500000000000 - (1000000 - t) * (e * 500000 - 2904739919) -
    (500000 - t) * G * 1000000 - S.pl * (S.aU - (e + G) * 1000000) - S.q * G * 1000000 +
    2 * S.z * G * 1000000 - S.z ^ 2 * (1000000 - t)
  ⟨cw * w * 1000000 + S.be * (e + G) * 1000000000000 + S.th * R,
    -((S.al * t * 1000000 + S.mu * S.aU) * S.X), -(S.be * t * S.Yb * 1000000),
    -(S.mu * t * S.X ^ 2), (1000000 + S.mu - S.th) * t * (S.X * S.Yb), S.th * t * S.Yb ^ 2⟩

/-- `N` over `10^12`. -/
def nZ (e G w : ℤ) : Z1 :=
  ⟨S.r0 * 500000 + 1000000 * (e + 2 * G - 2 * w), (1000000 - S.r0) * S.X,
    -((1000000 - S.r0) * S.Yb)⟩

/-- `Δ` over `10^18`. -/
def dZ (e t G w : ℤ) : Z2 :=
  let κ := 2 * w - e - 2 * G + 500000 - S.r0
  let r := 1000000 - S.r0
  ⟨r * (t * 500000 + (2 * w - e - G) * 1000000) - κ * t * 1000000,
    (κ * 1000000 - r * (t + S.s)) * S.X, 0, r * S.X ^ 2, -(r * (S.X * S.Yb)), 0⟩

/-- First form with its multiplier terms, rounded, over `10^12`. -/
def aM (c : ℤ × ℤ × ℤ × ℤ) : Z2 :=
  (((S.aZw I c.1 c.2.1 c.2.2.1 c.2.2.2).sub
    ((m.na.mul (S.nZ c.1 c.2.2.1 c.2.2.2)).smul 1000000)).sub
      ((S.dZ c.1 c.2.1 c.2.2.1 c.2.2.2).smul m.ka)).fdiv 1000000000000

/-- The part of the second form without `highT` and without `Δ`. -/
def bM (c : ℤ × ℤ × ℤ × ℤ) : Z2 :=
  ((S.aZw I c.1 c.2.1 c.2.2.1 c.2.2.2).sub
    ((m.nb.mul (S.nZ c.1 c.2.2.1 c.2.2.2)).smul 1000000)).fdiv 1000000000000

def ready4 (o : OD) : Ready :=
  let t0 := S.t0Z o
  let cz := S.cz I
  ⟨(((S.mL o.ph).smul (-1)).addc 500000000000).up.pn :: o.cs.map Z2.pn, (S.gapZ I o).pn,
    (corn4 I).map fun c =>
      ((Z4.comb 1000000000000000000000000 (S.bM I m c) c.2.1 cz
        (t0.addc (c.1 * 500000 + o.ph * c.2.2.1))).subl 1000000000000 m.kb
          (S.dZ c.1 c.2.1 c.2.2.1 c.2.2.2)).pn⟩

def polyOK4 (opts : List Opt) (T0 T : Tr) : Bool :=
  let As := (corn4 I).map fun c => (S.aM I m c).pn
  let A0 := (corn4 I).map fun c => (Z2.at0 (S.aM I m c)).pn
  let c0 := (Z2.at0 (S.cutL I S.M0)).pn
  let c1 := (S.cutL I S.M1).pn
  let c2 := (S.cutZ I).pn
  let rs := opts.map fun o => S.ready4 I m (S.comp I o)
  m.na.nonneg && m.nb.nonneg && m.kb.nonneg && decide (0 ≤ m.ka) &&
  opts.all (fun o => (S.comp I o).side && decide (0 ≤ (S.comp I o).ph) &&
    decide ((S.comp I o).ph ≤ 1000000)) &&
  T0.run (fun i n j m => gt2 i n j m c0) (fun _ i n j m => A0.all (gt2 i n j m)) 0 1 0 1 &&
  T.run (fun i n j m => gt2 i n j m c1 || gt2 i n j m c2)
    (fun k i n j m => match rs[k]? with
      | some r => As.all (gt2 i n j m) && r.ok i n j m
      | none => false) 0 1 0 1

end SP

inductive Cert4
  | se (m : ℤ) (l r : Cert4)
  | sh (m : ℤ) (l r : Cert4)
  | sG (m : ℤ) (l r : Cert4)
  | sw (m : ℤ) (l r : Cert4)
  | o3 (c : Cert3)
  | m4 (kind : ℕ) (s i : ℤ) (f : Flo)
  | sg (kind : ℕ) (i : ℤ) (f : Flo) (ps : List ℤ) (S : SP) (opts : List Opt) (T0 T : Tr)
  | sm (kind : ℕ) (i : ℤ) (f : Flo) (ps : List ℤ) (S : SP) (m : MP) (opts : List Opt) (T0 T : Tr)

/-- Scalar part common to the sign leaves. -/
def headOK (I : IC) (kd : ℕ) (i : ℤ) (f : Flo) (ps : List ℤ) (S : SP) : Bool :=
  I.cell.rootOK (val S.Yb) && I.cell.sOK2 (val S.s) (val i) kd && floOK4 I.cell (val S.s) f &&
  decide (f.r0 = S.r0) && decide (f.M0 = S.M0) &&
  decide (I.cell.chain (I.cell.kap (val S.Yb)) 0 ps = val S.pl) && S.scalOK I

def check4 : Cert4 → IC → Bool
  | .se m l r, I => check4 l { I with e1 := m } && check4 r { I with e0 := m }
  | .sh m l r, I => check4 l { I with h1 := m } && check4 r { I with h0 := m }
  | .sG m l r, I => check4 l { I with G1 := m } && check4 r { I with G0 := m }
  | .sw m l r, I => check4 l { I with w1 := m } && check4 r { I with w0 := m }
  | .o3 c, I => check3 c I
  | .m4 kd s i f, I => I.cell.good && I.cell.sOK2 (val s) (val i) kd && floOK4 I.cell (val s) f &&
      decide (I.cell.D1 < (1 - I.cell.h1) * val f.M0)
  | .sg kd i f ps S opts T0 T, I => headOK I kd i f ps S && S.polyOK I opts T0 T
  | .sm kd i f ps S m opts T0 T, I => headOK I kd i f ps S && S.polyOK4 I m opts T0 T

end DHK4.Shoulder
