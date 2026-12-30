module

public import DHK4.Cover.Bounds

@[expose] public section

namespace DHK4.Cover

open DenseHalfK4Free

/-- The low vertices outside the common low neighbourhood of a high edge form a low cover. -/
theorem low_compl_common_cover {k : ℕ} (W : WeightedK4Free k) (u v : Fin k)
    (_hu : ¬ W.deg u < 1 / 2) (_hv : ¬ W.deg v < 1 / 2) (hUV : W.G.Adj u v) :
    IsLowCover W
      (Finset.univ.filter (fun x : Fin k =>
        W.deg x < 1 / 2 ∧ ¬ (W.G.Adj u x ∧ W.G.Adj v x))) := by
  let C : Finset (Fin k) := Finset.univ.filter (fun x =>
    W.deg x < 1 / 2 ∧ ¬ (W.G.Adj u x ∧ W.G.Adj v x))
  change IsLowCover W C
  constructor
  · intro x hx
    exact (Finset.mem_filter.mp hx).2.1
  · intro x y hxy hx hy
    by_contra h
    have hxJ : W.G.Adj u x ∧ W.G.Adj v x := by
      by_contra hxJ
      exact h (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hx, hxJ⟩⟩))
    have hyJ : W.G.Adj u y ∧ W.G.Adj v y := by
      by_contra hyJ
      exact h (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hy, hyJ⟩⟩))
    exact W.no_k4 hUV hxJ.1 hyJ.1 hxJ.2 hyJ.2 hxy

/-- A global cover lower bound controls the two missing low masses at every high edge. -/
theorem high_edge_miss_ge {k : ℕ} (W : WeightedK4Free k) (k0 : ℝ)
    (hτ : TauGe W k0) {u v : Fin k} (hu : ¬ W.deg u < 1 / 2)
    (hv : ¬ W.deg v < 1 / 2) (hUV : W.G.Adj u v) :
    k0 ≤ missM W u + missM W v := by
  classical
  let C : Finset (Fin k) := Finset.univ.filter (fun x =>
    W.deg x < 1 / 2 ∧ ¬ (W.G.Adj u x ∧ W.G.Adj v x))
  have hC : IsLowCover W C := low_compl_common_cover W u v hu hv hUV
  have hcov := hτ C hC
  have hmissu : missM W u = ∑ x : Fin k,
      if W.deg x < 1 / 2 ∧ ¬ W.G.Adj u x then W.w x else 0 := by
    unfold missM degL WeightedK4Free.lam
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> simp_all <;> try linarith
  have hmissv : missM W v = ∑ x : Fin k,
      if W.deg x < 1 / 2 ∧ ¬ W.G.Adj v x then W.w x else 0 := by
    unfold missM degL WeightedK4Free.lam
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> simp_all <;> try linarith
  have hCsum : coverWeight W C = ∑ x : Fin k,
      if W.deg x < 1 / 2 ∧ ¬ (W.G.Adj u x ∧ W.G.Adj v x) then W.w x else 0 := by
    unfold coverWeight
    rw [Finset.sum_filter]
  rw [hCsum] at hcov
  rw [hmissu, hmissv]
  calc
    k0 ≤ ∑ x : Fin k, if W.deg x < 1 / 2 ∧ ¬ (W.G.Adj u x ∧ W.G.Adj v x) then W.w x else 0 := hcov
    _ ≤ (∑ x : Fin k, if W.deg x < 1 / 2 ∧ ¬ W.G.Adj u x then W.w x else 0) +
        ∑ x : Fin k, if W.deg x < 1 / 2 ∧ ¬ W.G.Adj v x then W.w x else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x hx
      split_ifs <;> simp_all <;> try linarith [W.w_nonneg x]

end DHK4.Cover
