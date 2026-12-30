module

public import H0Region.Bridge

/-! # Averaging over the ring edges, and Lemma E -/

@[expose] public section

namespace DenseHalfK4Free
namespace H0R

section Vector
variable {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]

/-- Walks with three edges, `⟨d, A d⟩`. -/
noncomputable def P4 (x : Fin k → ℝ) : ℝ := ∑ u, x u * nb G x u * nb G (fun v => x v * nb G x v) u
/-- Twice the pairs of edges with no edge in between: edge mass off `N(u) ∪ N(w)`, summed over ordered edges. -/
noncomputable def I2 (x : Fin k → ℝ) : ℝ :=
  ∑ u, x u * ∑ w, loc G x u w * ee G (fun v => x v - loc G x u v - loc G x w v)

theorem rest_nonneg {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hT : TriFreeOn G x) {u w : Fin k} (hu : x u ≠ 0)
    (hw : x w ≠ 0) (h : G.Adj u w) (v : Fin k) : 0 ≤ x v - loc G x u v - loc G x w v := by
  by_cases hv : x v = 0
  · simp [loc, hv]
  by_cases h1 : G.Adj u v
  · have h2 : ¬ G.Adj w v := fun h2 => hT u w v hu hw hv h h1 h2
    simp [loc, h1, h2]
  · simp only [loc, h1, ite_false, sub_zero]; split_ifs <;> linarith [hx v]

theorem I2_nonneg {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hT : TriFreeOn G x) : 0 ≤ I2 G x := by
  refine Finset.sum_nonneg fun u _ => ?_
  by_cases hu : x u = 0
  · simp [hu]
  refine mul_nonneg (hx u) (Finset.sum_nonneg fun w _ => ?_)
  by_cases hw : loc G x u w = 0
  · simp [hw]
  exact mul_nonneg (loc_nonneg G hx u w)
    (ee_nonneg G (rest_nonneg G hx hT hu (loc_adj G hw).2 (loc_adj G hw).1))

theorem sum_edges (x : Fin k → ℝ) : ∑ u, x u * ∑ w, loc G x u w = 2 * ee G x := by
  simp only [loc_mass]; unfold ee; ring

theorem sum_left (x : Fin k → ℝ) : ∑ u, x u * ∑ w, loc G x u w * cr G (loc G x u) x = P4 G x := by
  unfold P4
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, loc_mass, cr_loc]; ring

theorem sum_right (x : Fin k → ℝ) : ∑ u, x u * ∑ w, loc G x u w * cr G (loc G x w) x = P4 G x := by
  have h1 : ∀ u, ∑ w, loc G x u w * cr G (loc G x w) x = nb G (fun w => x w * cr G (loc G x w) x) u := fun u => by
    unfold loc; rw [nb]; exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
  simp only [h1]
  rw [pair_comm]; unfold P4
  exact Finset.sum_congr rfl fun u _ => by rw [cr_loc]; ring

/-- Sum of `K(uw) = e - e(N(u), N(w))` over the ordered edges. -/
theorem sum_K {x : Fin k → ℝ} (hT : TriFreeOn G x) :
    ∑ u, x u * ∑ w, loc G x u w * (ee G x - cr G (loc G x u) (loc G x w))
      = 4 * ee G x ^ 2 - 2 * P4 G x - I2 G x := by
  have hindep : ∀ y : Fin k, x y ≠ 0 → ee G (loc G x y) = 0 := fun y hy =>
    ee_zero G fun a b ha hb hab =>
      hT y a b hy (loc_adj G ha).2 (loc_adj G hb).2 (loc_adj G ha).1 (loc_adj G hb).1 hab
  have key : ∀ u w, x u * (loc G x u w * (ee G x - cr G (loc G x u) (loc G x w)))
      = x u * (loc G x u w * (2 * ee G x)) - x u * (loc G x u w * cr G (loc G x u) x)
        - x u * (loc G x u w * cr G (loc G x w) x)
        - x u * (loc G x u w * ee G (fun v => x v - loc G x u v - loc G x w v)) := by
    intro u w
    by_cases hu : x u = 0
    · simp [hu]
    by_cases hw : loc G x u w = 0
    · simp [hw]
    have hAA := hindep u hu
    have hBB := hindep w (loc_adj G hw).2
    set A := loc G x u
    set B := loc G x w
    set R : Fin k → ℝ := fun v => x v - A v - B v with hR
    have e1 : x = fun v => (A v + B v) + R v := by funext v; simp only [hR]; ring
    have e2 : ee G x = ee G (fun v => (A v + B v) + R v) := by rw [← e1]
    have e3 : cr G A x = cr G A (fun v => (A v + B v) + R v) := by rw [← e1]
    have e4 : cr G B x = cr G B (fun v => (A v + B v) + R v) := by rw [← e1]
    rw [ee_add' G (fun v => A v + B v) R, ee_add' G A B, cr_add_left, hAA, hBB] at e2
    rw [cr_add_right G (fun v => A v + B v) R, cr_add_right G A B, ee_self, hAA] at e3
    rw [cr_add_right G (fun v => A v + B v) R, cr_add_right G A B, ee_self, hBB, cr_comm G B A] at e4
    rw [e3, e4, e2]; ring
  have h1 : ∑ u, x u * ∑ w, loc G x u w * (2 * ee G x) = 4 * ee G x ^ 2 := by
    simp only [← Finset.sum_mul, ← mul_assoc]; rw [sum_edges]; ring
  have h2 := sum_left G x
  have h3 := sum_right G x
  simp only [Finset.mul_sum] at h1 h2 h3 ⊢
  simp only [key, Finset.sum_sub_distrib]
  rw [h1, h2, h3]; unfold I2; simp only [Finset.mul_sum]; ring

end Vector

namespace Cut
variable {k : ℕ} {W : WeightedK4Free k} (S : Cut W)

/-- The averaged bridge. -/
theorem averaged (hF : W.FailsStrict (cExt : ℝ)) {Pi : ℝ} (hh : 1 / 2 < S.h) (hDh : S.D ≤ S.h)
    (hb : BR S.h S.D S.E S.E2 Pi) (he : 0 < S.e) :
    S.e * (850 / 3249 - 1 / 4 + (S.h - 1 / 2) ^ 2 + S.D - S.E - Pi) + P4 S.R S.C + I2 S.R S.C / 2
      < 2 * S.e ^ 2 := by
  set Nt := 850 / 3249 - 1 / 4 + (S.h - 1 / 2) ^ 2 + S.D - S.E - Pi
  have hsum := sum_K S.R S.tri
  have hterm : ∀ u w, 0 ≤ S.C u * (loc S.R S.C u w * (ee S.R S.C - cr S.R (loc S.R S.C u) (loc S.R S.C w) - Nt)) ∧
      (S.C u * loc S.R S.C u w ≠ 0 →
        0 < S.C u * (loc S.R S.C u w * (ee S.R S.C - cr S.R (loc S.R S.C u) (loc S.R S.C w) - Nt))) := by
    intro u w
    by_cases hz : S.C u * loc S.R S.C u w = 0
    · rw [← mul_assoc, hz, zero_mul]; exact ⟨le_rfl, fun h => absurd rfl h⟩
    have hu := left_ne_zero_of_mul hz
    have hw := right_ne_zero_of_mul hz
    have := bridge hF S hh hDh hb (loc_adj S.R hw).1 hu (loc_adj S.R hw).2
    have hp : 0 < S.C u * (loc S.R S.C u w * (ee S.R S.C - cr S.R (loc S.R S.C u) (loc S.R S.C w) - Nt)) :=
      mul_pos (lt_of_le_of_ne (S.C0 u) (Ne.symm hu))
        (mul_pos (lt_of_le_of_ne (loc_nonneg S.R S.C0 u w) (Ne.symm hw)) (sub_pos.mpr this))
    exact ⟨hp.le, fun _ => hp⟩
  have hsplit : ∑ u, ∑ w, S.C u * (loc S.R S.C u w * (ee S.R S.C - cr S.R (loc S.R S.C u) (loc S.R S.C w) - Nt))
      = (4 * S.e ^ 2 - 2 * P4 S.R S.C - I2 S.R S.C) - 2 * S.e * Nt := by
    have h1 := sum_edges S.R S.C
    have h2 : ∑ u, S.C u * ∑ w, loc S.R S.C u w * Nt = 2 * S.e * Nt := by
      simp only [← Finset.sum_mul, ← mul_assoc]; rw [h1]; rfl
    unfold Cut.e at h2 ⊢
    rw [← hsum, ← h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hpos : 0 < ∑ u, ∑ w, S.C u * (loc S.R S.C u w *
      (ee S.R S.C - cr S.R (loc S.R S.C u) (loc S.R S.C w) - Nt)) := by
    by_contra hneg
    have h0 : ∑ u, ∑ w, S.C u * (loc S.R S.C u w *
      (ee S.R S.C - cr S.R (loc S.R S.C u) (loc S.R S.C w) - Nt)) = 0 :=
      le_antisymm (not_lt.mp hneg) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => (hterm u w).1)
    have h1 : ∀ u w, S.C u * loc S.R S.C u w = 0 := by
      intro u w
      by_contra hz
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => Finset.sum_nonneg fun w _ => (hterm u w).1).mp h0 u
        (Finset.mem_univ u)
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => (hterm u w).1).mp h2 w (Finset.mem_univ w)
      exact absurd h3 (ne_of_gt ((hterm u w).2 hz))
    have h4 := sum_edges S.R S.C
    simp only [Finset.mul_sum, h1, Finset.sum_const_zero] at h4
    unfold Cut.e at he; linarith
  rw [hsplit] at hpos
  linarith

/-- Hub edge degree missed by `x`: `∫ x_Z` over the hub vertices not joined to `x`. -/
noncomputable def r0 (x : Fin k) : ℝ := ∑ z, S.Z z * nb W.G S.Z z * (if W.G.Adj z x then 0 else 1)
/-- `⟨r0, d'⟩`. -/
noncomputable def T0 : ℝ := ∑ x, S.C x * nb S.R S.C x * S.r0 x

/-- **Lemma E.** Every hub edge is paid for by missing hub-ring pairs. Uses that `G` is K4-free. -/
theorem lemmaE : S.e * S.E ≤ S.T0 := by
  let mu : Fin k → ℝ := fun z => ∑ x, S.C x * nb S.R S.C x * (if W.G.Adj z x then 0 else 1)
  have hpair : ∀ z z', W.G.Adj z z' → S.e ≤ mu z + mu z' := by
    intro z z' hzz
    let ind : Fin k → ℝ := fun x => (if W.G.Adj z x then 0 else 1) + (if W.G.Adj z' x then 0 else 1)
    have hind : ∀ x, 0 ≤ ind x := fun x => by simp only [ind]; split_ifs <;> norm_num
    have h1 : ∀ x y, S.C x * (if S.R.Adj x y then S.C y else 0)
        ≤ S.C x * (if S.R.Adj x y then S.C y else 0) * ind x + S.C x * (if S.R.Adj x y then S.C y else 0) * ind y := by
      intro x y
      split_ifs with hxy
      · rw [← mul_add]
        refine le_mul_of_one_le_right (mul_nonneg (S.C0 x) (S.C0 y)) ?_
        by_contra hlt
        have hG := S.le x y hxy
        have a1 : W.G.Adj z x := by
          by_contra h; have := hind y; simp only [ind, h, ite_false] at hlt this ⊢
          have h3 : (0:ℝ) ≤ if W.G.Adj z' x then 0 else 1 := by split_ifs <;> norm_num
          linarith
        have a2 : W.G.Adj z' x := by
          by_contra h; have := hind y; simp only [ind, h, ite_false] at hlt this ⊢
          have h3 : (0:ℝ) ≤ if W.G.Adj z x then 0 else 1 := by split_ifs ; norm_num
          linarith
        have a3 : W.G.Adj z y := by
          by_contra h; have := hind x; simp only [ind, h, ite_false] at hlt this ⊢
          have h3 : (0:ℝ) ≤ if W.G.Adj z' y then 0 else 1 := by split_ifs <;> norm_num
          linarith
        have a4 : W.G.Adj z' y := by
          by_contra h; have := hind x; simp only [ind, h, ite_false] at hlt this ⊢
          have h3 : (0:ℝ) ≤ if W.G.Adj z y then 0 else 1 := by split_ifs ; norm_num
          linarith
        exact W.no_k4 hzz a1 a3 a2 a4 hG
      · simp
    have h2 : 2 * S.e = ∑ x, ∑ y, S.C x * (if S.R.Adj x y then S.C y else 0) := by
      unfold Cut.e ee nb; simp only [Finset.mul_sum]; ring_nf
    have hL : ∑ x, ∑ y, S.C x * (if S.R.Adj x y then S.C y else 0) * ind x = mu z + mu z' := by
      simp only [mu]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]; simp only [ind, nb]; ring
    have hR : ∑ x, ∑ y, S.C x * (if S.R.Adj x y then S.C y else 0) * ind y = mu z + mu z' := by
      rw [← hL, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : S.R.Adj x y
      · simp only [h, h.symm, ite_true]; ring
      · have h' : ¬ S.R.Adj y x := fun q => h q.symm
        simp [h, h']
    have h3 : 2 * S.e ≤ ∑ x, ∑ y, (S.C x * (if S.R.Adj x y then S.C y else 0) * ind x
        + S.C x * (if S.R.Adj x y then S.C y else 0) * ind y) := by
      rw [h2]; exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h1 x y
    simp only [Finset.sum_add_distrib] at h3
    rw [hL, hR] at h3; linarith
  have hT : S.T0 = ∑ z, S.Z z * nb W.G S.Z z * mu z := by
    unfold T0 r0; simp only [mu, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
  have h4 : ∑ z, ∑ z', S.Z z * (if W.G.Adj z z' then S.Z z' else 0) * S.e
      ≤ ∑ z, ∑ z', S.Z z * (if W.G.Adj z z' then S.Z z' else 0) * (mu z + mu z') := by
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hpair z z' h) (mul_nonneg (S.Z0 z) (S.Z0 z'))
    · simp
  have h5 : ∑ z, ∑ z', S.Z z * (if W.G.Adj z z' then S.Z z' else 0) * S.e = 2 * (S.e * S.E) := by
    unfold Cut.E ee nb; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring
  have h6 : ∑ z, ∑ z', S.Z z * (if W.G.Adj z z' then S.Z z' else 0) * mu z = S.T0 := by
    rw [hT]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
  have h7 : ∑ z, ∑ z', S.Z z * (if W.G.Adj z z' then S.Z z' else 0) * mu z' = S.T0 := by
    rw [← h6, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : W.G.Adj x y
    · simp only [h, h.symm, ite_true]; ring
    · have h' : ¬ W.G.Adj y x := fun q => h q.symm
      simp [h, h']
  simp only [mul_add, Finset.sum_add_distrib] at h4
  rw [h5, h6, h7] at h4; linarith

end Cut
end H0R
end DenseHalfK4Free
