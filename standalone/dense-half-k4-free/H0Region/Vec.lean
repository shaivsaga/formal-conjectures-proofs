module

public import DenseHalfK4Free.Core

/-! # Weighted edge calculus for the H0 region: two-graph profiles, neighbourhood profiles -/

@[expose] public section

namespace DenseHalfK4Free
namespace H0R

section Vector

variable {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]

/-- Edge mass between two profiles. -/
noncomputable def cr (x y : Fin k → ℝ) : ℝ := ∑ v, x v * nb G y v

theorem cr_comm (x y : Fin k → ℝ) : cr G x y = cr G y x := pair_comm G x y

theorem cr_nonneg {x y : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hy : ∀ u, 0 ≤ y u) : 0 ≤ cr G x y :=
  Finset.sum_nonneg fun v _ => mul_nonneg (hx v) (nb_nonneg G hy v)

theorem cr_add_left (x y z : Fin k → ℝ) : cr G (fun u => x u + y u) z = cr G x z + cr G y z := by
  unfold cr; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
theorem cr_smul_left (a : ℝ) (x z : Fin k → ℝ) : cr G (fun u => a * x u) z = a * cr G x z := by
  unfold cr; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
theorem cr_add_right (x y z : Fin k → ℝ) : cr G z (fun u => x u + y u) = cr G z x + cr G z y := by
  rw [cr_comm, cr_add_left, cr_comm G x, cr_comm G y]
theorem cr_smul_right (a : ℝ) (x z : Fin k → ℝ) : cr G z (fun u => a * x u) = a * cr G z x := by
  rw [cr_comm, cr_smul_left, cr_comm]

theorem ee_self (x : Fin k → ℝ) : cr G x x = 2 * ee G x := by unfold cr ee; ring

theorem ee_add' (x y : Fin k → ℝ) : ee G (fun u => x u + y u) = ee G x + ee G y + cr G x y := ee_add G x y

theorem ee_zero {x : Fin k → ℝ} (h : ∀ u v, x u ≠ 0 → x v ≠ 0 → ¬ G.Adj u v) : ee G x = 0 := by
  unfold ee nb
  have : ∀ v, x v * ∑ u, (if G.Adj v u then x u else 0) = 0 := by
    intro v
    by_cases hv : x v = 0
    · simp [hv]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
      split_ifs with huv
      · by_contra hu; exact h v u hv hu huv
      · rfl
  simp [this]

/-- The part of the profile `x` next to `u`. -/
def loc (x : Fin k → ℝ) (u v : Fin k) : ℝ := if G.Adj u v then x v else 0

theorem loc_nonneg {x : Fin k → ℝ} (h : ∀ u, 0 ≤ x u) (u v : Fin k) : 0 ≤ loc G x u v := by
  unfold loc; split_ifs; exacts [h v, le_rfl]
theorem loc_mass (x : Fin k → ℝ) (u : Fin k) : ∑ v, loc G x u v = nb G x u := rfl
theorem loc_adj {x : Fin k → ℝ} {u v : Fin k} (h : loc G x u v ≠ 0) : G.Adj u v ∧ x v ≠ 0 := by
  unfold loc at h; split_ifs at h with h1; exacts [⟨h1, h⟩, absurd rfl h]
theorem cr_loc (x y : Fin k → ℝ) (u : Fin k) : cr G (loc G x u) y = nb G (fun v => x v * nb G y v) u := by
  unfold cr loc; rw [nb]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

variable (G' : SimpleGraph (Fin k)) [DecidableRel G'.Adj]

theorem nb_le_of_sub (hle : ∀ a b, G'.Adj a b → G.Adj a b) {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (v : Fin k) :
    nb G' x v ≤ nb G x v :=
  Finset.sum_le_sum fun u _ => by
    by_cases h : G'.Adj v u
    · simp [h, hle _ _ h]
    · simp only [h, ite_false]; split_ifs; exacts [hx u, le_rfl]

theorem cr_le_of_sub (hle : ∀ a b, G'.Adj a b → G.Adj a b) {x y : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u)
    (hy : ∀ u, 0 ≤ y u) : cr G' x y ≤ cr G x y :=
  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (nb_le_of_sub G G' hle hy v) (hx v)

theorem ee_le_of_sub (hle : ∀ a b, G'.Adj a b → G.Adj a b) {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) :
    ee G' x ≤ ee G x := by
  have := cr_le_of_sub G G' hle hx hx
  rw [ee_self, ee_self] at this; linarith

end Vector

end H0R
end DenseHalfK4Free
