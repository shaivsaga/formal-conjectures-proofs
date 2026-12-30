module

public import DenseHalfK4Free.Core

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free

/-- Restrict to the neighbours of u. Inside this profile use Mantel, and
bound the remaining contribution to each degree by the outside mass. -/
private theorem local_moment {k : ℕ} (W : WeightedK4Free k) {x : Fin k → ℝ}
    (hx : ∀ u, 0 ≤ x u) (u : Fin k) :
    nb W.G (fun v => x v * nb W.G x v) u ≤
      (∑ v, x v) * nb W.G x u - nb W.G x u ^ 2 / 2 := by
  let y := fun v => if W.G.Adj u v then x v else 0
  have hy : ∀ v, 0 ≤ y v := by
    intro v
    unfold y
    split <;> first | exact hx v | exact le_rfl
  have hd : ∀ v, 0 ≤ x v - y v := by
    intro v
    unfold y
    split <;> simp [hx v]
  have htri : TriFreeOn W.G y := W.triFree_nbhd u fun v hv => by
    by_contra hn
    exact hv (ite_eq_right hn)
  have hm := mantel W.G hy htri
  have hmass : (∑ v, y v) = nb W.G x u := rfl
  have hpoint (v : Fin k) : nb W.G x v ≤
      nb W.G y v + ((∑ z, x z) - nb W.G x u) := by
    have h := nb_le_mass W.G hd v
    rw [nb_sub, Finset.sum_sub_distrib, hmass] at h
    linarith
  calc
    _ = ∑ v, y v * nb W.G x v := by
      apply Finset.sum_congr rfl
      intro v _
      unfold y
      split <;> simp
    _ ≤ ∑ v, y v * (nb W.G y v + ((∑ z, x z) - nb W.G x u)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpoint v) (hy v)
    _ = 2 * ee W.G y + nb W.G x u * ((∑ z, x z) - nb W.G x u) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ee, hmass]
      ring
    _ ≤ _ := by rw [hmass] at hm; linarith

theorem second_moment {k : ℕ} (W : WeightedK4Free k) {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) :
    ∑ v, x v * nb W.G x v ^ 2 ≤ 4 / 3 * (∑ v, x v) * ee W.G x := by
  have h : (∑ v, x v * nb W.G x v ^ 2) ≤
      (∑ v, x v) * (∑ v, x v * nb W.G x v) - (∑ v, x v * nb W.G x v ^ 2) / 2 := by
    calc
      _ = ∑ v, (x v * nb W.G x v) * nb W.G x v :=
        Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ u, x u * nb W.G (fun v => x v * nb W.G x v) u := (pair_comm W.G x _).symm
      _ ≤ ∑ u, x u * ((∑ v, x v) * nb W.G x u - nb W.G x u ^ 2 / 2) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (local_moment W hx u) (hx u)
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
  unfold ee
  linarith

theorem clique_bound {k : ℕ} (W : WeightedK4Free k) {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) :
    ee W.G x ≤ (∑ v, x v) ^ 2 / 3 := by
  have ht : 0 ≤ ∑ v, x v := Finset.sum_nonneg fun v _ => hx v
  have hcs := (cauchy hx (nb W.G x)).trans
    (mul_le_mul_of_nonneg_left (second_moment W hx) ht)
  have he : (∑ v, x v * nb W.G x v) = 2 * ee W.G x := by unfold ee; ring
  rw [he] at hcs
  rcases (ee_nonneg W.G hx).eq_or_lt with h | h
  · rw [← h]; positivity
  · apply le_of_mul_le_mul_right _ h
    linarith

end DHK4.Cover
