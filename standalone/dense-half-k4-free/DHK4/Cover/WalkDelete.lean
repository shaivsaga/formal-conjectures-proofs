module

public import DHK4.Cover.WalkTail

/-! # The deletion estimates (20) -/

@[expose] public section

namespace DHK4.Cover.Walk
open DenseHalfK4Free
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- Low mass missed by `x`. -/
noncomputable def Ms (x : Fin k) : ℝ := W.lam - nb W.G (lowProfile W) x

theorem Ms_nonneg (x : Fin k) : 0 ≤ Ms W x :=
  sub_nonneg.mpr (nb_le_mass W.G (lowProfile_nonneg W) x)

open Classical in
/-- Degree deleted at `x` (towards earlier high vertices). -/
noncomputable def chg (pivot : Fin k → Fin k) (x : Fin k) : ℝ :=
  ∑ y, (if pre (Ms W) y x then highProfile W y else 0) * (if W.G.Adj (pivot x) y then 0 else 1)

open Classical in
/-- Missing mass over the earlier high vertices. -/
noncomputable def before (x : Fin k) : ℝ := ∑ y, if pre (Ms W) y x then highProfile W y * Ms W y else 0

theorem chg_nonneg (pivot : Fin k → Fin k) (x : Fin k) : 0 ≤ chg W pivot x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (by split_ifs; exacts [highProfile_nonneg W y, le_rfl])
    (by split_ifs <;> norm_num)

theorem exists_pivots (hM : ∀ x, ¬ W.deg x < 1 / 2 → Ms W x < W.lam) :
    ∃ pivot : Fin k → Fin k, ∀ x, ¬ W.deg x < 1 / 2 →
      (W.G.Adj x (pivot x) ∧ W.deg (pivot x) < 1 / 2) ∧
      (W.lam - Ms W x) * chg W pivot x ≤ before W x := by
  classical
  have h : ∀ x, ∃ z, ¬ W.deg x < 1 / 2 → (W.G.Adj x z ∧ W.deg z < 1 / 2) ∧
      (W.lam - Ms W x) * ∑ y, (if pre (Ms W) y x then highProfile W y else 0) * (if W.G.Adj z y then 0 else 1)
        ≤ before W x := by
    intro x
    by_cases hx : W.deg x < 1 / 2
    · exact ⟨x, fun h => absurd hx h⟩
    have hpos : 0 < nb W.G (lowProfile W) x := by
      have := hM x hx; unfold Ms at this; linarith
    obtain ⟨z, h1, h2, h3⟩ := exists_pivot W.G (lowProfile_nonneg W)
      (f := fun y => if pre (Ms W) y x then highProfile W y else 0)
      (fun y => by split_ifs; exacts [highProfile_nonneg W y, le_rfl]) x hpos
    refine ⟨z, fun _ => ⟨⟨h1, lowProfile_support W z h2⟩, ?_⟩⟩
    have e1 : W.lam - Ms W x = nb W.G (lowProfile W) x := by unfold Ms; ring
    rw [e1]
    refine h3.trans (le_of_eq ?_)
    unfold before
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [lowProfile_mass]
    split_ifs
    · rfl
    · simp
  choose p hp using h
  refine ⟨p, fun x hx => ⟨(hp x hx).1, ?_⟩⟩
  exact (hp x hx).2

open Classical in
/-- Every deleted edge is charged to its later endpoint. -/
theorem loss_charge (pivot : Fin k → Fin k) {P : Fin k → ℝ} (hP0 : ∀ v, 0 ≤ P v)
    (hP : ∀ v, P v ≤ highProfile W v) :
    ee W.G P - ee (graph W W.lam (Ms W) pivot) P
      ≤ ∑ x, if W.lam / 3 ≤ Ms W x then P x * chg W pivot x else 0 := by
  set R := graph W W.lam (Ms W) pivot with hR
  let T : Fin k → Fin k → ℝ := fun x y => if W.lam / 3 ≤ Ms W x then
    P x * ((if pre (Ms W) y x then highProfile W y else 0) * (if W.G.Adj (pivot x) y then 0 else 1)) else 0
  have T0 : ∀ x y, 0 ≤ T x y := by
    intro x y
    simp only [T]
    split_ifs
    all_goals first
      | exact le_rfl
      | exact mul_nonneg (hP0 x) (mul_nonneg (highProfile_nonneg W y) (by norm_num))
      | exact mul_nonneg (hP0 x) (mul_nonneg le_rfl (by norm_num))
  have rule : ∀ x y, del W W.lam (Ms W) pivot x y → P x * P y ≤ T x y := by
    rintro x y ⟨h1, h2, h3⟩
    simp only [T, h1, h2, h3, ite_true, ite_false, mul_one]
    exact mul_le_mul_of_nonneg_left (hP y) (hP0 x)
  have key : ∀ x y, P x * (if W.G.Adj x y then P y else 0) - P x * (if R.Adj x y then P y else 0)
      ≤ T x y + T y x := by
    intro x y
    have s1 := T0 x y; have s2 := T0 y x
    by_cases hG : W.G.Adj x y
    · by_cases hA : R.Adj x y
      · rw [ite_eq_left hG, ite_eq_left hA]; linarith
      · rw [ite_eq_left hG, ite_eq_right hA]
        have hdel : del W W.lam (Ms W) pivot x y ∨ del W W.lam (Ms W) pivot y x := by
          by_contra hc; push Not at hc; exact hA ⟨hG, hc.1, hc.2⟩
        rcases hdel with h | h
        · have := rule x y h; linarith
        · have := rule y x h; linarith
    · have hA : ¬ R.Adj x y := fun h => hG h.1
      rw [ite_eq_right hG, ite_eq_right hA]; linarith
  have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => key x y
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  have e1 : ∑ x, ∑ y, P x * (if W.G.Adj x y then P y else 0) = 2 * ee W.G P := by
    unfold ee nb; simp only [Finset.mul_sum]; ring_nf
  have e2 : ∑ x, ∑ y, P x * (if R.Adj x y then P y else 0) = 2 * ee R P := by
    unfold ee nb; simp only [Finset.mul_sum]; ring_nf
  have e3 : ∑ x, ∑ y, T x y = ∑ x, if W.lam / 3 ≤ Ms W x then P x * chg W pivot x else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [T]
    split_ifs
    · unfold chg; rw [Finset.mul_sum]
    · simp
  have e4 : ∑ x, ∑ y, T y x = ∑ x, if W.lam / 3 ≤ Ms W x then P x * chg W pivot x else 0 := by
    rw [Finset.sum_comm, e3]
  rw [e1, e2, e3, e4] at hs
  linarith

/-- `D`, the missing mass over all high vertices. -/
noncomputable def Dt : ℝ := ∑ x, highProfile W x * Ms W x
open Classical in
/-- Its part over the heavy vertices. -/
noncomputable def Db : ℝ := ∑ x, if W.lam / 3 ≤ Ms W x then highProfile W x * Ms W x else 0

variable {W}

/-- `J₀ ≤ M (h - M)` turns the averaged charge into a density in the missing mass. -/
theorem chg_le {pivot : Fin k → Fin k} {J0 q g : ℝ} (hJ : 0 < J0) {x : Fin k} (hx : Ms W x < W.lam)
    (hJx : J0 ≤ Ms W x * (W.lam - Ms W x)) (hc : (W.lam - Ms W x) * chg W pivot x ≤ before W x)
    (hg : q ≤ (W.lam - Ms W x) * g) :
    J0 * (chg W pivot x - g) ≤ Ms W x * max 0 (before W x - q) := by
  have ha : 0 < W.lam - Ms W x := sub_pos.mpr hx
  have h1 : (W.lam - Ms W x) * (chg W pivot x - g) ≤ max 0 (before W x - q) :=
    le_trans (by linarith) (le_max_right _ _)
  have h2 := mul_le_mul_of_nonneg_left h1 (Ms_nonneg W x)
  rcases le_total (chg W pivot x - g) 0 with h | h
  · have h3 : 0 ≤ Ms W x * max 0 (before W x - q) := mul_nonneg (Ms_nonneg W x) (le_max_left _ _)
    nlinarith
  · have := mul_le_mul_of_nonneg_right hJx h
    linarith

/-- First half of (20): the whole deleted cost. -/
theorem loss_total {pivot : Fin k → Fin k} {J0 bh Dp : ℝ} (hJ : 0 < J0)
    (hM : ∀ x, ¬ W.deg x < 1 / 2 → Ms W x < W.lam)
    (hJx : ∀ x, ¬ W.deg x < 1 / 2 → W.lam / 3 ≤ Ms W x → J0 ≤ Ms W x * (W.lam - Ms W x))
    (hp : ∀ x, ¬ W.deg x < 1 / 2 → (W.lam - Ms W x) * chg W pivot x ≤ before W x)
    (hD : Dt W ≤ Dp) (hb : Db W ≤ bh) (hbD : bh ≤ Dp) :
    ee W.G (highProfile W) - ee (graph W W.lam (Ms W) pivot) (highProfile W)
      ≤ bh * (2 * Dp - bh) / (2 * J0) := by
  classical
  have hch := loss_charge W pivot (highProfile_nonneg W) (fun v => le_rfl)
  let a : Fin k → ℝ := fun x => if W.lam / 3 ≤ Ms W x then highProfile W x * Ms W x else 0
  have ha : ∀ x, 0 ≤ a x := fun x => by
    simp only [a]; split_ifs; exacts [mul_nonneg (highProfile_nonneg W x) (Ms_nonneg W x), le_rfl]
  have haM : ∀ x, a x ≤ highProfile W x * Ms W x := fun x => by
    simp only [a]; split_ifs; exacts [le_rfl, mul_nonneg (highProfile_nonneg W x) (Ms_nonneg W x)]
  have hDb : Db W = ∑ x, a x := rfl
  have hDb0 : 0 ≤ Db W := hDb ▸ Finset.sum_nonneg fun x _ => ha x
  have hDbD : Db W ≤ Dt W := Finset.sum_le_sum fun x _ => haM x
  have hbef : ∀ x, before W x ≤ (∑ y, if pre (Ms W) y x then a y else 0) - (-(Dt W - Db W)) := by
    intro x
    have : before W x ≤ ∑ y, ((if pre (Ms W) y x then a y else 0) + (highProfile W y * Ms W y - a y)) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have := haM y
      split_ifs <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    change before W x ≤ _ + (Dt W - Db W) at this
    linarith
  have hpt : ∀ x, J0 * (if W.lam / 3 ≤ Ms W x then highProfile W x * chg W pivot x else 0)
      ≤ a x * max 0 ((∑ y, if pre (Ms W) y x then a y else 0) - (-(Dt W - Db W))) := by
    intro x
    by_cases hB : W.lam / 3 ≤ Ms W x
    · by_cases hx : highProfile W x = 0
      · simp [a, hx]
      have hh := highProfile_support W x hx
      have h1 := chg_le (g := 0) (q := 0) hJ (hM x hh) (hJx x hh hB) (hp x hh) (by simp)
      have h2 : Ms W x * max 0 (before W x - 0) ≤
          Ms W x * max 0 ((∑ y, if pre (Ms W) y x then a y else 0) - (-(Dt W - Db W))) :=
        mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith [hbef x])) (Ms_nonneg W x)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (highProfile_nonneg W x)
      simp only [a, hB, ite_true] at h3 ⊢
      linarith
    · simp [a, hB]
  have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [← Finset.mul_sum] at hs
  have ht := tail_sum (Ms W) a ha (-(Dt W - Db W)) Finset.univ
  rw [← hDb, max_eq_right (by linarith : 0 ≤ Db W - (-(Dt W - Db W))),
    max_eq_right (by linarith : 0 ≤ -(-(Dt W - Db W)))] at ht
  have hfin : J0 * (ee W.G (highProfile W) - ee (graph W W.lam (Ms W) pivot) (highProfile W))
      ≤ bh * (2 * Dp - bh) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hch hJ.le
    nlinarith [mul_nonneg hDb0 (sub_nonneg.mpr hD),
      mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ 2 * Dp - bh - Db W)]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Second half of (20): the net loss on every high subprofile. -/
theorem loss_net {pivot : Fin k → Fin k} {J0 P0 Dp : ℝ} {g P : Fin k → ℝ} (hJ : 0 < J0) (hP00 : 0 ≤ P0)
    (hM : ∀ x, ¬ W.deg x < 1 / 2 → Ms W x < W.lam)
    (hJx : ∀ x, ¬ W.deg x < 1 / 2 → W.lam / 3 ≤ Ms W x → J0 ≤ Ms W x * (W.lam - Ms W x))
    (hp : ∀ x, ¬ W.deg x < 1 / 2 → (W.lam - Ms W x) * chg W pivot x ≤ before W x)
    (hg0 : ∀ x, 0 ≤ g x)
    (hg : ∀ x, ¬ W.deg x < 1 / 2 → W.lam / 3 ≤ Ms W x → P0 ≤ (W.lam - Ms W x) * g x)
    (hD : Dt W ≤ Dp) (hP0 : ∀ v, 0 ≤ P v) (hP : ∀ v, P v ≤ highProfile W v) :
    2 * (ee W.G P - ee (graph W W.lam (Ms W) pivot) P - ∑ x, P x * g x) ≤ max 0 (Dp - P0) ^ 2 / J0 := by
  classical
  have hch := loss_charge W pivot hP0 hP
  let a : Fin k → ℝ := fun x => highProfile W x * Ms W x
  have ha : ∀ x, 0 ≤ a x := fun x => mul_nonneg (highProfile_nonneg W x) (Ms_nonneg W x)
  have hpt : ∀ x, J0 * ((if W.lam / 3 ≤ Ms W x then P x * chg W pivot x else 0) - P x * g x)
      ≤ a x * max 0 ((∑ y, if pre (Ms W) y x then a y else 0) - P0) := by
    intro x
    have hr : 0 ≤ a x * max 0 ((∑ y, if pre (Ms W) y x then a y else 0) - P0) :=
      mul_nonneg (ha x) (le_max_left _ _)
    by_cases hB : W.lam / 3 ≤ Ms W x
    · by_cases hx : highProfile W x = 0
      · have : P x = 0 := le_antisymm (hx ▸ hP x) (hP0 x)
        simpa [this] using hr
      have hh := highProfile_support W x hx
      have h1 := chg_le hJ (hM x hh) (hJx x hh hB) (hp x hh) (hg x hh hB)
      have hm : 0 ≤ Ms W x * max 0 (before W x - P0) := mul_nonneg (Ms_nonneg W x) (le_max_left _ _)
      have h3 := mul_le_mul_of_nonneg_left h1 (hP0 x)
      have h4 := mul_le_mul_of_nonneg_right (hP x) hm
      have e : a x * max 0 ((∑ y, if pre (Ms W) y x then a y else 0) - P0)
          = highProfile W x * (Ms W x * max 0 (before W x - P0)) := by
        simp only [a, before]; ring
      rw [e, ite_eq_left hB]
      linarith
    · rw [ite_eq_right hB]
      have := mul_nonneg hJ.le (mul_nonneg (hP0 x) (hg0 x))
      linarith
  have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  have ht := tail_sum (Ms W) a ha P0 Finset.univ
  rw [max_eq_left (by linarith : -P0 ≤ 0)] at ht
  have e : ∑ x, a x = Dt W := rfl
  rw [e] at ht
  have hmono : max 0 (Dt W - P0) ^ 2 ≤ max 0 (Dp - P0) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith)) 2
  rw [le_div_iff₀ hJ]
  have h1 := mul_le_mul_of_nonneg_left hch hJ.le
  linarith

end DHK4.Cover.Walk
