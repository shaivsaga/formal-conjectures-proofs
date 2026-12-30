module

public import BSharpCap.CapCertCheck
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! # Soundness of the integer affine forms and of the scaled building blocks of the checker -/

@[expose] public section

namespace DenseHalfK4Free
namespace Cap

/-- The linear part. -/
noncomputable def AF.lin (a : AF) (ε : Fin 6 → ℝ) : ℝ :=
  a.g0 * ε 0 + a.g1 * ε 1 + a.g2 * ε 2 + a.g3 * ε 3 + a.g4 * ε 4 + a.g5 * ε 5

/-- `a` encloses `x` at the point `ε` of the unit cube. -/
def Enc (ε : Fin 6 → ℝ) (a : AF) (x : ℝ) : Prop := |x - (a.c + a.lin ε)| ≤ a.r

def Cube (ε : Fin 6 → ℝ) : Prop := ∀ i, |ε i| ≤ 1

namespace Enc

variable {ε : Fin 6 → ℝ} {a b : AF} {x y : ℝ}

theorem k (n : Int) : Enc ε (AF.k n) n := by simp [Enc, AF.k, AF.lin]

theorem add (ha : Enc ε a x) (hb : Enc ε b y) : Enc ε (a.add b) (x + y) := by
  unfold Enc at *
  have e : x + y - (((a.add b).c : ℝ) + (a.add b).lin ε) = (x - (a.c + a.lin ε)) + (y - (b.c + b.lin ε)) := by
    simp only [AF.add, AF.lin]; push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have : (((a.add b).r : Nat) : ℝ) = a.r + b.r := by simp [AF.add]
  rw [this]; linarith

theorem sub (ha : Enc ε a x) (hb : Enc ε b y) : Enc ε (a.sub b) (x - y) := by
  unfold Enc at *
  have e : x - y - (((a.sub b).c : ℝ) + (a.sub b).lin ε) = (x - (a.c + a.lin ε)) - (y - (b.c + b.lin ε)) := by
    simp only [AF.sub, AF.lin]; push_cast; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have : (((a.sub b).r : Nat) : ℝ) = a.r + b.r := by simp [AF.sub]
  rw [this]; linarith

theorem sm (n : Int) (ha : Enc ε a x) : Enc ε (AF.sm n a) (n * x) := by
  unfold Enc at *
  have e : n * x - (((AF.sm n a).c : ℝ) + (AF.sm n a).lin ε) = n * (x - (a.c + a.lin ε)) := by
    simp only [AF.sm, AF.lin]; push_cast; ring
  rw [e, abs_mul]
  have : (((AF.sm n a).r : Nat) : ℝ) = |(n : ℝ)| * a.r := by simp [AF.sm, Nat.cast_natAbs]
  rw [this]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem lin_le (hε : Cube ε) (a : AF) : |a.lin ε| ≤ (a.rad : ℝ) - a.r := by
  have h : ∀ (g : Int) i, |(g : ℝ) * ε i| ≤ (g.natAbs : ℝ) := fun g i => by
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (hε i)
  have e : (a.rad : ℝ) - a.r = a.g0.natAbs + a.g1.natAbs + a.g2.natAbs + a.g3.natAbs + a.g4.natAbs + a.g5.natAbs := by
    simp only [AF.rad]; push_cast; ring
  rw [e]; unfold AF.lin
  have a0 := abs_le.mp (h a.g0 0); have a1 := abs_le.mp (h a.g1 1); have a2 := abs_le.mp (h a.g2 2)
  have a3 := abs_le.mp (h a.g3 3); have a4 := abs_le.mp (h a.g4 4); have a5 := abs_le.mp (h a.g5 5)
  exact abs_le.mpr ⟨by linarith [a0.1, a1.1, a2.1, a3.1, a4.1, a5.1], by linarith [a0.2, a1.2, a2.2, a3.2, a4.2, a5.2]⟩

theorem dev (hε : Cube ε) (ha : Enc ε a x) : |x - a.c| ≤ a.rad := by
  have e : x - a.c = (x - (a.c + a.lin ε)) + a.lin ε := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have := lin_le hε a; unfold Enc at ha; linarith

theorem mul (hε : Cube ε) (ha : Enc ε a x) (hb : Enc ε b y) : Enc ε (a.mul b) (x * y) := by
  have da := dev hε ha
  have db := dev hε hb
  unfold Enc at *
  have e : x * y - (((a.mul b).c : ℝ) + (a.mul b).lin ε)
      = (x - a.c) * (y - b.c) + a.c * (y - (b.c + b.lin ε)) + b.c * (x - (a.c + a.lin ε)) := by
    simp only [AF.mul, AF.lin]; push_cast; ring
  have r : (((a.mul b).r : Nat) : ℝ) = a.rad * b.rad + |(a.c : ℝ)| * b.r + |(b.c : ℝ)| * a.r := by
    simp only [AF.mul]; push_cast [Nat.cast_natAbs]; ring
  rw [e, r]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  exact add_le_add (add_le_add (mul_le_mul da db (abs_nonneg _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))) (mul_le_mul_of_nonneg_left ha (abs_nonneg _))

theorem pos (hε : Cube ε) (ha : Enc ε a x) (h : a.pos = true) : 0 ≤ x := by
  have d := abs_le.mp (dev hε ha)
  have : ((a.rad : Int) : ℝ) ≤ a.c := by exact_mod_cast of_decide_eq_true h
  rw [Int.cast_natCast] at this; linarith

theorem neg (hε : Cube ε) (ha : Enc ε a x) (h : a.neg = true) : x < 0 := by
  have d := abs_le.mp (dev hε ha)
  have : ((a.c : ℝ) + ((a.rad : Int) : ℝ)) < 0 := by exact_mod_cast of_decide_eq_true h
  rw [Int.cast_natCast] at this; linarith

end Enc

/-- A number of `[l, h]` is `((l+h) + (h-l) ε) / 2`. -/
theorem side_eps {l h : Int} {x : ℝ} (h0 : (l : ℝ) ≤ x) (h1 : x ≤ h) : ∃ e : ℝ, |e| ≤ 1 ∧ 2 * x = (l + h) + (h - l) * e := by
  rcases (h0.trans h1).eq_or_lt with hh | hh
  · exact ⟨0, by norm_num, by linarith⟩
  · have hp : (0 : ℝ) < h - l := by linarith
    refine ⟨(2 * x - (l + h)) / (h - l), ?_, by field_simp; ring⟩
    rw [abs_le, le_div_iff₀ hp, div_le_iff₀ hp]; constructor <;> linarith

/-- A point in units of `2⁻²⁰` lies in `[l, h]`. -/
def In1 (l h : Int) (x : ℝ) : Prop := (l : ℝ) ≤ 1048576 * x ∧ 1048576 * x ≤ h

theorem In1.half {l h m : Int} {x : ℝ} (hx : In1 l h x) : In1 l m x ∨ In1 m h x :=
  (le_total (1048576 * x) (m : ℝ)).imp (fun a => ⟨hx.1, a⟩) fun a => ⟨a, hx.2⟩

theorem box_eps {l0 h0 l1 r1 l2 h2 l3 h3 l4 h4 l5 h5 : Int} {x0 x1 x2 x3 x4 x5 : ℝ} (i0 : In1 l0 h0 x0) (i1 : In1 l1 r1 x1)
    (i2 : In1 l2 h2 x2) (i3 : In1 l3 h3 x3) (i4 : In1 l4 h4 x4) (i5 : In1 l5 h5 x5) :
    ∃ ε, Cube ε ∧ Enc ε (AF.v0 l0 h0) (2097152 * x0) ∧ Enc ε (AF.v1 l1 r1) (2097152 * x1) ∧
      Enc ε (AF.v2 l2 h2) (2097152 * x2) ∧ Enc ε (AF.v3 l3 h3) (2097152 * x3) ∧
      Enc ε (AF.v4 l4 h4) (2097152 * x4) ∧ Enc ε (AF.v5 l5 h5) (2097152 * x5) := by
  obtain ⟨e0, a0, b0⟩ := side_eps i0.1 i0.2
  obtain ⟨e1, a1, b1⟩ := side_eps i1.1 i1.2
  obtain ⟨e2, a2, b2⟩ := side_eps i2.1 i2.2
  obtain ⟨e3, a3, b3⟩ := side_eps i3.1 i3.2
  obtain ⟨e4, a4, b4⟩ := side_eps i4.1 i4.2
  obtain ⟨e5, a5, b5⟩ := side_eps i5.1 i5.2
  refine ⟨![e0, e1, e2, e3, e4, e5], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  all_goals
    unfold Enc AF.lin
    simp only [AF.v0, AF.v1, AF.v2, AF.v3, AF.v4, AF.v5, Matrix.cons_val]
    push_cast
    rw [abs_nonpos_iff]; linarith

/-- Composite enclosures are discharged by the following ordinary tactic sequence at each use site. -/

theorem Enc.of_eq {ε : Fin 6 → ℝ} {a : AF} {x y : ℝ} (h : Enc ε a x) (e : x = y) : Enc ε a y := e ▸ h

/-! ### The family and its real quantities -/

/-- The cap, a function of `d` and `e`. -/
noncomputable def Fam.cap (f : Fam) (d e : ℝ) : ℝ := (f.A + f.B * d + f.C * d ^ 2 + f.F * e) / (16 * f.n)
/-- Half of the largest density. -/
noncomputable def Fam.hm (f : Fam) : ℝ := f.hM / (16 * f.n)
noncomputable def Fam.dm (f : Fam) : ℝ := f.dM / (16 * f.n)
/-- Edge mass outside `N(y)`. -/
noncomputable def Fam.Es (f : Fam) (d z S : ℝ) : ℝ := f.hm - S + d ^ 2 * z
/-- Missing mass. -/
def Ds (d z S : ℝ) : ℝ := d * (1 - d) - S + 2 * (d ^ 2 * z)

/-- The two bounds for `K* / d²`. -/
def kz : Bool → ℝ → ℝ
  | false, z => 2 * z - 8 * z ^ 2
  | true, z => z - 8 * z ^ 3

structure Fam.Ok (f : Fam) : Prop where
  n0 : (0 : ℝ) < f.n
  cc : (f.cc : ℝ) = 16 * f.n * (425 / 6498)
  dm0 : 0 ≤ f.dm

theorem Fam.ok_sound {f : Fam} (h : f.ok = true) : f.Ok := by
  unfold Fam.ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : (0 : ℝ) < f.n := by exact_mod_cast h.1.1
  have h2 : (6498 : ℝ) * f.cc = 6800 * f.n := by exact_mod_cast h.1.2
  have h3 : (0 : ℝ) ≤ f.dM := by exact_mod_cast h.2
  exact ⟨h1, by linarith, div_nonneg h3 (by linarith)⟩

theorem T_val : ((T : ℤ) : ℝ) = 2097152 := by norm_num [T]
theorem T2_val : ((T2 : ℤ) : ℝ) = 2097152 ^ 2 := by norm_num [T2]
theorem T3_val : ((T3 : ℤ) : ℝ) = 2097152 ^ 3 := by norm_num [T3]
theorem T5_val : ((T5 : ℤ) : ℝ) = 2097152 ^ 5 := by norm_num [T5]

theorem hmN {f : Fam} (hf : f.Ok) : (f.hM : ℝ) = 16 * f.n * f.hm := by
  have := hf.n0; unfold Fam.hm; field_simp

section Blocks

variable {f : Fam} (hf : f.Ok) {ε : Fin 6 → ℝ} (hε : Cube ε) {d z s p : ℝ} {ad az as ap : AF}
  (hd : Enc ε ad (2097152 * d)) (hz : Enc ε az (2097152 * z)) (hs : Enc ε as (2097152 * s)) (hp : Enc ε ap (2097152 * p))
include hε

section
include hd
omit hε in
theorem enc_h1 : Enc ε (h1 ad) (2097152 * (1 - d)) := by
  unfold h1
  refine Enc.of_eq (by
      aesop (add safe [Enc.mul, Enc.add, Enc.sub, Enc.sm, Enc.k])) ?_
  rw [T_val]; ring

include hz in
theorem enc_e3 : Enc ε (e3 ad az) (2097152 ^ 3 * (d ^ 2 * z)) := by
  unfold e3
  refine Enc.of_eq (by
      aesop (add safe [Enc.mul, Enc.add, Enc.sub, Enc.sm, Enc.k])) ?_
  ring

include hz in
theorem enc_K5 (w : Bool) :
    Enc ε (K5 w ad az) (2097152 ^ 5 * (d ^ 2 * kz w z)) := by
  cases w <;> unfold K5 <;> dsimp only <;> refine Enc.of_eq (by
      aesop (add safe [Enc.mul, Enc.add, Enc.sub, Enc.sm, Enc.k])) ?_ <;> push_cast [T_val, T2_val] <;>
    unfold kz <;> ring

include hp in
theorem enc_m2 : Enc ε (m2 ad ap) (2 * 2097152 ^ 2 * (1 / 2 - p * (1 - d))) := by
  have h := enc_h1 hd
  unfold m2
  refine Enc.of_eq (by
      aesop (add safe [Enc.mul, Enc.add, Enc.sub, Enc.sm, Enc.k])) ?_
  push_cast [T2_val]; ring
end

include hf

include hd hz hs in
theorem enc_S3 : Enc ε (S3 f ad az as) (16 * f.n * 2097152 ^ 3 * (f.cap d (d ^ 2 * z) + s)) := by
  have h := enc_e3 hε hd hz
  have := hf.n0
  unfold S3
  refine Enc.of_eq (by
      aesop (add safe [Enc.mul, Enc.add, Enc.sub, Enc.sm, Enc.k])) ?_
  push_cast [T_val, T2_val, T3_val]; unfold Fam.cap; field_simp; ring

include hd hz hs in
theorem enc_E3 : Enc ε (E3 f ad az as) (16 * f.n * 2097152 ^ 3 * f.Es d z (f.cap d (d ^ 2 * z) + s)) := by
  have h := enc_e3 hε hd hz
  have h' := enc_S3 hf hε hd hz hs
  unfold E3
  refine Enc.of_eq (by
      aesop (add safe [Enc.mul, Enc.add, Enc.sub, Enc.sm, Enc.k])) ?_
  push_cast [T3_val]; rw [hmN hf]; unfold Fam.Es; ring

include hd hz hs in
theorem enc_D3 : Enc ε (D3 f ad az as) (16 * f.n * 2097152 ^ 3 * Ds d z (f.cap d (d ^ 2 * z) + s)) := by
  have h := enc_e3 hε hd hz
  have h' := enc_S3 hf hε hd hz hs
  have h'' := enc_h1 hd
  unfold D3
  refine Enc.of_eq (by
      aesop (add safe [Enc.mul, Enc.add, Enc.sub, Enc.sm, Enc.k])) ?_
  push_cast [T_val]; unfold Ds; ring

end Blocks

end Cap
end DenseHalfK4Free
