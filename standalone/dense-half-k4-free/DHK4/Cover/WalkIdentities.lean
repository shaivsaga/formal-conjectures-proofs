module

public import DHK4.Cover.WalkRetained
public import DHK4.Cover.HighEdge

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free

/-- The total high-vertex missing-low mass is the defect coordinate `D`. -/
theorem high_miss_mass_eq_DVal {k : ℕ} (W : WeightedK4Free k) :
    (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v * missM W v else 0) = DVal W := by
  let L : Finset (Fin k) := Finset.univ.filter (fun v => W.deg v < 1 / 2)
  let H : Finset (Fin k) := Finset.univ.filter (fun v => ¬ W.deg v < 1 / 2)
  have hL : (∑ v : Fin k, if W.deg v < 1 / 2 then W.w v else 0) = L.sum (fun v => W.w v) := by
    symm
    exact Finset.sum_filter (fun v : Fin k => W.deg v < 1 / 2) (fun v : Fin k => W.w v)
  have hH : (∑ v : Fin k, if ¬ W.deg v < 1 / 2 then W.w v else 0) = H.sum (fun v => W.w v) := by
    symm
    exact Finset.sum_filter (fun v : Fin k => ¬ W.deg v < 1 / 2) (fun v : Fin k => W.w v)
  have hsumH : (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v * missM W v else 0) =
      H.sum (fun v => W.w v * missM W v) := by
    symm
    exact Finset.sum_filter (fun v : Fin k => ¬ W.deg v < 1 / 2) (fun v : Fin k => W.w v * missM W v)
  have hcross : H.sum (fun v => W.w v * degL W v) = DenseHalfK4Free.WeightedK4Free.vMass W := by
    rw [show H = Finset.univ.filter (fun v => ¬ W.deg v < 1 / 2) from rfl]
    rw [Finset.sum_filter]
    unfold degL DenseHalfK4Free.WeightedK4Free.vMass
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hlowy : W.deg y < 1 / 2
    · have hnot : ¬ (2⁻¹ : ℝ) ≤ W.deg y := by norm_num; linarith
      simp [hnot]
    · have hhigh : (2⁻¹ : ℝ) ≤ W.deg y := by norm_num; linarith
      simp [hhigh]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hadj : W.G.Adj y x
      · have hadj' : W.G.Adj x y := hadj.symm
        by_cases hx' : W.deg x < 2⁻¹
        · simp [hx', hadj, hadj']
          ring
        · simp [hx', hadj, hadj']
      · have hadj' : ¬ W.G.Adj x y := fun h => hadj h.symm
        by_cases hx' : W.deg x < 2⁻¹
        · simp [hx', hadj, hadj']
        · simp [hx', hadj, hadj']
  rw [hsumH]
  unfold DVal missM tVal
  unfold DenseHalfK4Free.WeightedK4Free.lam
  rw [hL]
  have hUL : H ∪ L = Finset.univ := by
    ext x
    simp only [H, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ]
    constructor
    · intro _
      trivial
    · intro _
      by_cases h : W.deg x < 1 / 2
      · exact Or.inr ⟨trivial, h⟩
      · exact Or.inl ⟨trivial, h⟩
  have hdis : Disjoint H L := by
    apply Finset.disjoint_left.mpr
    intro x hxH hxL
    have hxH' : ¬ W.deg x < 1 / 2 := by simpa [H] using hxH
    have hxL' : W.deg x < 1 / 2 := by simpa [L] using hxL
    exact hxH' hxL'
  have hpart : H.sum (fun v => W.w v) + L.sum (fun v => W.w v) = 1 := by
    rw [← W.w_sum, ← Finset.sum_union hdis, hUL]
  have hmul : H.sum (fun v => W.w v) = 1 - L.sum (fun v => W.w v) := by linarith
  calc
    H.sum (fun v => W.w v * (L.sum (fun u => W.w u) - degL W v)) =
        L.sum (fun u => W.w u) * H.sum (fun v => W.w v) - H.sum (fun v => W.w v * degL W v) := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib]
          congr 1
          rw [← Finset.sum_mul]
          ring
    _ = (L.sum (fun u => W.w u)) * (1 - L.sum (fun u => W.w u)) - DenseHalfK4Free.WeightedK4Free.vMass W := by
          rw [hmul, hcross]

/-- A cover supplied to the walk is bounded below by the `InBounds` tau floor. -/
theorem cover_weight_ge_floor {k : ℕ} {W : WeightedK4Free k} {B : Bounds}
    {S : Finset (Fin k)} (hI : InBounds W B) (hS : IsLowCover W S) :
    aVal W + B.s ≤ coverWeight W S := hI.tau_lo S hS

/-- The supplied cover forces the walk threshold below the cap. -/
theorem floor_le_cap_of_cover {k : ℕ} {W : WeightedK4Free k} {B : Bounds}
    {S : Finset (Fin k)} {k_cap : ℝ} (hI : InBounds W B)
    (hS : IsLowCover W S) (hSwt : coverWeight W S ≤ k_cap) :
    aVal W + B.s ≤ k_cap := by
  exact (cover_weight_ge_floor hI hS).trans hSwt

end DHK4.Cover
