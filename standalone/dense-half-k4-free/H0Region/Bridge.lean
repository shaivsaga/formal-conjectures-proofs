module

public import H0Region.BridgeQuad

/-! # The bridge over one ring edge, on a real weighted graph -/

@[expose] public section

namespace DenseHalfK4Free
namespace H0R

/-- A hub `Z`, a ring `C` and a triangle-free subgraph `R` of `G` on the ring. Profiles may split vertices. -/
structure Cut {k : ℕ} (W : WeightedK4Free k) where
  R : SimpleGraph (Fin k)
  dec : DecidableRel R.Adj
  le : ∀ a b, R.Adj a b → W.G.Adj a b
  C : Fin k → ℝ
  Z : Fin k → ℝ
  C0 : ∀ v, 0 ≤ C v
  Z0 : ∀ v, 0 ≤ Z v
  sum : ∀ v, C v + Z v = W.w v
  tri : TriFreeOn R C

attribute [instance] Cut.dec

namespace Cut
variable {k : ℕ} {W : WeightedK4Free k} (S : Cut W)

/-- Hub mass. -/
noncomputable def h : ℝ := ∑ v, S.Z v
/-- Edge mass inside the hub. -/
noncomputable def E : ℝ := ee W.G S.Z
/-- Edge mass of the triangle-free ring graph. -/
noncomputable def e : ℝ := ee S.R S.C
/-- Deleted edge mass. -/
noncomputable def E2 : ℝ := ee W.G S.C - ee S.R S.C
/-- Hub mass missed by `x`. -/
noncomputable def M (x : Fin k) : ℝ := S.h - nb W.G S.Z x
/-- Missing hub-ring mass. -/
noncomputable def D : ℝ := ∑ v, S.C v * S.M v

theorem h0 : 0 ≤ S.h := Finset.sum_nonneg fun v _ => S.Z0 v
theorem M0 (x : Fin k) : 0 ≤ S.M x := sub_nonneg.mpr (nb_le_mass W.G S.Z0 x)
theorem E0 : 0 ≤ S.E := ee_nonneg W.G S.Z0
theorem e0 : 0 ≤ S.e := ee_nonneg S.R S.C0
theorem E20 : 0 ≤ S.E2 := sub_nonneg.mpr (ee_le_of_sub W.G S.R S.le S.C0)
theorem D0 : 0 ≤ S.D := Finset.sum_nonneg fun v _ => mul_nonneg (S.C0 v) (S.M0 v)
theorem massC : ∑ v, S.C v = 1 - S.h := by
  have h1 : ∑ v, (S.C v + S.Z v) = 1 := (Finset.sum_congr rfl fun v _ => S.sum v).trans W.w_sum
  rw [Finset.sum_add_distrib] at h1; unfold h; linarith

theorem crZ (x : Fin k → ℝ) : cr W.G x S.Z = S.h * ∑ v, x v - ∑ v, x v * S.M v := by
  unfold cr M
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

end Cut

/-- Value of a side `S + p Z`. -/
theorem side_val {k : ℕ} {W : WeightedK4Free k} (S : Cut W) (x : Fin k → ℝ) (p : ℝ) :
    ee W.G (fun v => x v + p * S.Z v)
      = ee S.R x + (ee W.G x - ee S.R x) + p ^ 2 * S.E + p * (S.h * ∑ v, x v - ∑ v, x v * S.M v) := by
  rw [ee_add' W.G x (fun v => p * S.Z v), ee_smul, cr_smul_right, S.crZ]; unfold Cut.E; ring

theorem ident {h E D DA DB DR P Q q d1 d2 x p Pi : ℝ} (hD : D = DA + DB + DR) :
    (1 - x) * (x ^ 2 * q + x * P + d1 + p ^ 2 * E + p * (h * (1 / 2 - p * h) - (DA + x * DR)))
      + x * ((1 - x) ^ 2 * q + (1 - x) * Q + d2 + (1 - p) ^ 2 * E
          + (1 - p) * (h * (1 / 2 - (1 - p) * h) - (DB + (1 - x) * DR)))
    = x * (1 - x) * (P + Q + q - (850 / 3249 - 1 / 4 + (h - 1 / 2) ^ 2 + D - E - Pi)) + 425 / 6498
      + ((1 - x) * d1 + x * d2)
      - ((h * (x - p) - (x - 1 / 2) / 2) ^ 2 + (850 / 3249 - 1 / 4) * (x - 1 / 2) ^ 2 - E * (x - p) ^ 2
          + (x - p) * (x * DB - (1 - x) * DA) + Pi * (x * (1 - x))) := by
  subst hD; ring

theorem bridge {k : ℕ} {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (S : Cut W) {Pi : ℝ}
    (hh : 1 / 2 < S.h) (hDh : S.D ≤ S.h) (hb : BR S.h S.D S.E S.E2 Pi) {u w : Fin k} (huw : S.R.Adj u w)
    (hu : S.C u ≠ 0) (hw : S.C w ≠ 0) :
    850 / 3249 - 1 / 4 + (S.h - 1 / 2) ^ 2 + S.D - S.E - Pi
      < S.e - cr S.R (loc S.R S.C u) (loc S.R S.C w) := by
  obtain ⟨M0, hM0, hFM⟩ := hF
  have hc : (cExt : ℝ) = 425 / 6498 := by norm_num [cExt]
  rw [hc] at hM0
  have hpos : 0 < S.h := by linarith
  set A := loc S.R S.C u with hA
  set B := loc S.R S.C w with hB
  let Rr : Fin k → ℝ := fun v => S.C v - A v - B v
  have hA0 : ∀ v, 0 ≤ A v := loc_nonneg S.R S.C0 u
  have hB0 : ∀ v, 0 ≤ B v := loc_nonneg S.R S.C0 w
  have hR0 : ∀ v, 0 ≤ Rr v := by
    intro v
    by_cases hv : S.C v = 0
    · simp [Rr, hA, hB, loc, hv]
    by_cases h1 : S.R.Adj u v
    · have h2 : ¬ S.R.Adj w v := fun h2 => S.tri u w v hu hw hv huw h1 h2
      simp [Rr, hA, hB, loc, h1, h2]
    · simp only [Rr, hA, hB, loc, h1, ite_false, sub_zero]
      split_ifs <;> linarith [S.C0 v]
  have hindep : ∀ y : Fin k, S.C y ≠ 0 → ee S.R (loc S.R S.C y) = 0 := fun y hy =>
    ee_zero S.R fun a b ha hb hab =>
      S.tri y a b hy (loc_adj S.R ha).2 (loc_adj S.R hb).2 (loc_adj S.R ha).1 (loc_adj S.R hb).1 hab
  have hAA : ee S.R A = 0 := hindep u hu
  have hBB : ee S.R B = 0 := hindep w hw
  set P := cr S.R A Rr with hP
  set Q := cr S.R B Rr with hQ
  set q := ee S.R Rr with hq
  -- the two sides of the ring
  let sA : ℝ → Fin k → ℝ := fun x v => A v + x * Rr v
  let sB : ℝ → Fin k → ℝ := fun x v => B v + (1 - x) * Rr v
  have hsum : ∀ x v, sA x v + sB x v = S.C v := fun x v => by simp only [sA, sB, Rr]; ring
  have heA : ∀ x, ee S.R (sA x) = x ^ 2 * q + x * P := fun x => by
    have := ee_add' S.R A (fun v => x * Rr v)
    rw [hAA, ee_smul, cr_smul_right] at this
    simp only [sA]; rw [this]; ring
  have heB : ∀ x, ee S.R (sB x) = (1 - x) ^ 2 * q + (1 - x) * Q := fun x => by
    have := ee_add' S.R B (fun v => (1 - x) * Rr v)
    rw [hBB, ee_smul, cr_smul_right] at this
    simp only [sB]; rw [this]; ring
  have hK : S.e - cr S.R A B = P + Q + q := by
    have e1 : S.C = fun v => (A v + B v) + Rr v := by funext v; simp only [Rr]; ring
    have e2 : S.e = ee S.R (fun v => (A v + B v) + Rr v) := by unfold Cut.e; rw [← e1]
    rw [e2, ee_add' S.R (fun v => A v + B v) Rr, ee_add' S.R A B, cr_add_left, hAA, hBB]; ring
  rw [hK]
  set DA := ∑ v, A v * S.M v with hDA
  set DB := ∑ v, B v * S.M v with hDB
  set DR := ∑ v, Rr v * S.M v with hDR
  have hDsum : S.D = DA + DB + DR := by
    rw [hDA, hDB, hDR, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp only [Rr]; ring
  have hDA0 : 0 ≤ DA := Finset.sum_nonneg fun v _ => mul_nonneg (hA0 v) (S.M0 v)
  have hDB0 : 0 ≤ DB := Finset.sum_nonneg fun v _ => mul_nonneg (hB0 v) (S.M0 v)
  have hDR0 : 0 ≤ DR := Finset.sum_nonneg fun v _ => mul_nonneg (hR0 v) (S.M0 v)
  let p : ℝ → ℝ := fun x => (1 / 2 - (∑ v, A v + x * ∑ v, Rr v)) * S.h⁻¹
  have hph : ∀ x, ∑ v, sA x v = 1 / 2 - p x * S.h := fun x => by
    simp only [sA, p, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mul_assoc, inv_mul_cancel₀ hpos.ne']; ring
  have hphB : ∀ x, ∑ v, sB x v = 1 / 2 - (1 - p x) * S.h := fun x => by
    have h1 : ∑ v, sA x v + ∑ v, sB x v = 1 - S.h := by
      rw [← Finset.sum_add_distrib, ← S.massC]; exact Finset.sum_congr rfl fun v _ => hsum x v
    have := hph x; linarith
  have hMA : ∀ x, ∑ v, sA x v * S.M v = DA + x * DR := fun x => by
    rw [hDA, hDR, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp only [sA]; ring
  have hMB : ∀ x, ∑ v, sB x v * S.M v = DB + (1 - x) * DR := fun x => by
    rw [hDB, hDR, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp only [sB]; ring
  let fA : ℝ → ℝ := fun x => ee W.G (fun v => sA x v + p x * S.Z v)
  let fB : ℝ → ℝ := fun x => ee W.G (fun v => sB x v + (1 - p x) * S.Z v)
  let d1 : ℝ → ℝ := fun x => ee W.G (sA x) - ee S.R (sA x)
  let d2 : ℝ → ℝ := fun x => ee W.G (sB x) - ee S.R (sB x)
  have hfA : ∀ x, fA x = x ^ 2 * q + x * P + d1 x + p x ^ 2 * S.E
      + p x * (S.h * (1 / 2 - p x * S.h) - (DA + x * DR)) := fun x => by
    simp only [fA, d1]; rw [side_val S (sA x) (p x), hph, hMA, heA]
  have hfB : ∀ x, fB x = (1 - x) ^ 2 * q + (1 - x) * Q + d2 x + (1 - p x) ^ 2 * S.E
      + (1 - p x) * (S.h * (1 / 2 - (1 - p x) * S.h) - (DB + (1 - x) * DR)) := fun x => by
    simp only [fB, d2]; rw [side_val S (sB x) (1 - p x), hphB, hMB, heB]
  have hsA0 : ∀ x, 0 ≤ x → ∀ v, 0 ≤ sA x v := fun x h0 v => add_nonneg (hA0 v) (mul_nonneg h0 (hR0 v))
  have hsB0 : ∀ x, x ≤ 1 → ∀ v, 0 ≤ sB x v := fun x h1 v =>
    add_nonneg (hB0 v) (mul_nonneg (by linarith) (hR0 v))
  -- weighted average of the two sides
  have hav : ∀ x, 0 ≤ x → x ≤ 1 → (1 - x) * fA x + x * fB x
      ≤ x * (1 - x) * (P + Q + q - (850 / 3249 - 1 / 4 + (S.h - 1 / 2) ^ 2 + S.D - S.E - Pi)) + 425 / 6498 := by
    intro x h0 h1
    have hd1 : 0 ≤ d1 x := sub_nonneg.mpr (ee_le_of_sub W.G S.R S.le (hsA0 x h0))
    have hd2 : 0 ≤ d2 x := sub_nonneg.mpr (ee_le_of_sub W.G S.R S.le (hsB0 x h1))
    have hd : d1 x + d2 x ≤ S.E2 := by
      have e1 : S.C = fun v => sA x v + sB x v := by funext v; exact (hsum x v).symm
      have g1 := ee_add' W.G (sA x) (sB x)
      have g2 := ee_add' S.R (sA x) (sB x)
      have g3 := cr_le_of_sub W.G S.R S.le (hsA0 x h0) (hsB0 x h1)
      unfold Cut.E2; rw [e1, g1, g2]; simp only [d1, d2]; linarith
    have hq2 := br_all (x := x) (T := x - p x) hb hDh hDA0 hDB0 (by linarith : DA + DB ≤ S.D) hd1 hd2 hd h0 h1
    rw [hfA, hfB, ident (Pi := Pi) hDsum]
    linarith
  have hp : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ p x ∧ p x ≤ 1 := by
    intro x h0 h1
    have g1 := hph x; have g2 := hphB x
    have g3 : 0 ≤ ∑ v, sA x v := Finset.sum_nonneg fun v _ => hsA0 x h0 v
    have g4 : 0 ≤ ∑ v, sB x v := Finset.sum_nonneg fun v _ => hsB0 x h1 v
    constructor
    · by_contra hn; push Not at hn; nlinarith [mul_pos (neg_pos.mpr hn) hpos]
    · by_contra hn; push Not at hn; nlinarith [mul_pos (sub_pos.mpr hn) hpos]
  have hbig : ∀ x, 0 ≤ x → x ≤ 1 → M0 ≤ max (fA x) (fB x) := by
    intro x h0 h1
    obtain ⟨p0, p1⟩ := hp x h0 h1
    have hx0 : ∀ v, 0 ≤ sA x v + p x * S.Z v := fun v => add_nonneg (hsA0 x h0 v) (mul_nonneg p0 (S.Z0 v))
    have hrest : (fun v => W.w v - (sA x v + p x * S.Z v)) = fun v => sB x v + (1 - p x) * S.Z v := by
      funext v; rw [← S.sum v, ← hsum x v]; ring
    have hle : ∀ v, sA x v + p x * S.Z v ≤ W.w v := fun v => by
      have : 0 ≤ sB x v + (1 - p x) * S.Z v :=
        add_nonneg (hsB0 x h1 v) (mul_nonneg (by linarith) (S.Z0 v))
      rw [← congrFun hrest v] at this; linarith
    have hm : ∑ v, (sA x v + p x * S.Z v) = 1 / 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hph]; unfold Cut.h; ring
    have := WeightedK4Free.FailsAt.profile hFM hx0 hle hm
    rw [hrest] at this; exact this
  have hcA : Continuous fA := by
    have : fA = fun x => x ^ 2 * ee W.G Rr + x * cr W.G A Rr + ee W.G A + p x ^ 2 * S.E
        + p x * (S.h * (1 / 2 - p x * S.h) - (DA + x * DR)) := by
      funext x
      simp only [fA]; rw [side_val S (sA x) (p x), hph, hMA]
      have := ee_add' W.G A (fun v => x * Rr v)
      rw [ee_smul, cr_smul_right] at this
      simp only [sA]; rw [this]; ring
    rw [this]; simp only [p]; fun_prop
  have hcB : Continuous fB := by
    have : fB = fun x => (1 - x) ^ 2 * ee W.G Rr + (1 - x) * cr W.G B Rr + ee W.G B + (1 - p x) ^ 2 * S.E
        + (1 - p x) * (S.h * (1 / 2 - (1 - p x) * S.h) - (DB + (1 - x) * DR)) := by
      funext x
      simp only [fB]; rw [side_val S (sB x) (1 - p x), hphB, hMB]
      have := ee_add' W.G B (fun v => (1 - x) * Rr v)
      rw [ee_smul, cr_smul_right] at this
      simp only [sB]; rw [this]; ring
    rw [this]; simp only [p]; fun_prop
  have hA_start : fA 0 ≤ 425 / 6498 := by have := hav 0 le_rfl zero_le_one; linarith
  have hB_end : fB 1 ≤ 425 / 6498 := by have := hav 1 zero_le_one le_rfl; linarith
  have h0lt : fA 0 - fB 0 ≤ 0 := by
    rcases le_max_iff.mp (hbig 0 le_rfl zero_le_one) with h | h <;> linarith
  have h1lt : 0 ≤ fA 1 - fB 1 := by
    rcases le_max_iff.mp (hbig 1 zero_le_one le_rfl) with h | h <;> linarith
  obtain ⟨x, ⟨x0, x1⟩, hx⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) (hcA.sub hcB).continuousOn
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h0lt, h1lt⟩)
  have hx' : fA x = fB x := sub_eq_zero.mp hx
  have hbx := hbig x x0 x1
  rw [hx', max_self] at hbx
  have hfin := hav x x0 x1
  rw [hx'] at hfin
  have h2 : 0 < x * (1 - x) * (P + Q + q - (850 / 3249 - 1 / 4 + (S.h - 1 / 2) ^ 2 + S.D - S.E - Pi)) := by
    linarith
  have h3 : 0 ≤ x * (1 - x) := mul_nonneg x0 (by linarith)
  have := pos_of_mul_pos_right h2 h3
  linarith

end H0R
end DenseHalfK4Free
