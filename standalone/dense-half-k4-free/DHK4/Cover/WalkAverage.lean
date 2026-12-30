module

public import DHK4.Cover.WalkGraph

@[expose] public section

namespace DHK4.Cover.Walk
open DenseHalfK4Free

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

/-- Summing a uniform lower bound for the edge complement gives the walk's first average inequality. -/
theorem edge_average_lower {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    {x : Fin k → ℝ} (hx : ∀ v, 0 ≤ x v) (hT : TriFreeOn G x) {q : ℝ}
    (hq : ∀ u v, G.Adj u v → q ≤ ee G x - cr G (loc G x u) (loc G x v)) :
    2 * ee G x * q ≤ 4 * ee G x ^ 2 := by
  have hsum := sum_K G hT
  have hqsum : 2 * ee G x * q ≤
      ∑ u, x u * ∑ v, loc G x u v * (ee G x - cr G (loc G x u) (loc G x v)) := by
    have hloc : ∀ u v, 0 ≤ x u * loc G x u v := fun u v =>
      mul_nonneg (hx u) (loc_nonneg G hx u v)
    have hq' : ∀ u v, x u * loc G x u v * q ≤
        x u * loc G x u v * (ee G x - cr G (loc G x u) (loc G x v)) := by
      intro u v
      by_cases huv : G.Adj u v
      · exact mul_le_mul_of_nonneg_left (hq u v huv) (hloc u v)
      · simp [loc, huv]
    have hsumq : ∑ u, x u * ∑ v, loc G x u v * q = 2 * ee G x * q := by
      calc
        ∑ u, x u * ∑ v, loc G x u v * q =
            (∑ u, x u * ∑ v, loc G x u v) * q := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro u hu
              calc
                x u * ∑ v, loc G x u v * q =
                    ∑ v, x u * (loc G x u v * q) := by rw [Finset.mul_sum]
                _ = ∑ v, (x u * loc G x u v) * q := by
                  apply Finset.sum_congr rfl
                  intro v hv
                  ring
                _ = (x u * ∑ v, loc G x u v) * q := by
                  have hlocsum : (∑ v, x u * loc G x u v) =
                      x u * ∑ v, loc G x u v := by
                    rw [Finset.mul_sum]
                  rw [← Finset.sum_mul]
                  exact congrArg (fun t : ℝ => t * q) hlocsum
        _ = _ := by rw [sum_edges]
    calc
      2 * ee G x * q = ∑ u, x u * ∑ v, loc G x u v * q := hsumq.symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro u hu
        calc
          x u * ∑ v, loc G x u v * q =
              ∑ v, x u * (loc G x u v * q) := by rw [Finset.mul_sum]
          _ ≤ ∑ v, x u * (loc G x u v * (ee G x - cr G (loc G x u) (loc G x v))) :=
            Finset.sum_le_sum fun v hv => by simpa [mul_assoc] using hq' u v
          _ = x u * ∑ v, loc G x u v * (ee G x - cr G (loc G x u) (loc G x v)) := by
            rw [Finset.mul_sum]
  have hi : 0 ≤ I2 G x := I2_nonneg G hx hT
  have hp : 0 ≤ P4 G x := by
    unfold P4
    have hxn : ∀ v, 0 ≤ x v * nb G x v :=
      fun v => mul_nonneg (hx v) (nb_nonneg G hx v)
    exact Finset.sum_nonneg fun u _ =>
      mul_nonneg (mul_nonneg (hx u) (nb_nonneg G hx u))
        (nb_nonneg G hxn u)
  rw [hsum] at hqsum
  linarith

end Vector

end DHK4.Cover.Walk
