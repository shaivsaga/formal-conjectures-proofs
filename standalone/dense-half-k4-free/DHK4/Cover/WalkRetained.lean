module

public import DHK4.Cover.WalkMass

@[expose] public section

namespace DHK4.Cover.Walk

open DenseHalfK4Free

/-- The retained triangle-free graph inherits nonnegativity and the Mantel bound. -/
theorem retained_mantel {k : ℕ} (W : WeightedK4Free k) {Z : Fin k → ℝ} {h : ℝ}
    (hZ : ∀ z, 0 ≤ Z z) (hZm : ∑ z, Z z = h)
    (hZhigh : ∀ z, Z z ≠ 0 → W.deg z < 1 / 2)
    {M : Fin k → ℝ} (hM : ∀ x, M x = h - nb W.G Z x)
    (pivot : Fin k → Fin k)
    (hpiv : ∀ x, ¬ W.deg x < 1 / 2 → W.G.Adj x (pivot x) ∧ W.deg (pivot x) < 1 / 2)
    {X : Fin k → ℝ} (hX : ∀ x, X x ≠ 0 → ¬ W.deg x < 1 / 2)
    (hX0 : ∀ x, 0 ≤ X x) :
    ee (graph W h M pivot) X ≤ (∑ x, X x) ^ 2 / 4 := by
  classical
  exact mantel (graph W h M pivot) hX0
    (graph_triFree W hZ hZm hZhigh hM pivot hpiv hX)

theorem retained_le_original {k : ℕ} (W : WeightedK4Free k) {Z : Fin k → ℝ} {h : ℝ}
    (pivot : Fin k → Fin k) {X : Fin k → ℝ} (hX0 : ∀ x, 0 ≤ X x) :
    ee (graph W h (fun x => h - nb W.G Z x) pivot) X ≤ ee W.G X := by
  classical
  apply ee_le_of_sub (G := W.G) (G' := graph W h (fun x => h - nb W.G Z x) pivot)
  · intro a b hab
    exact hab.1
  · exact hX0

end DHK4.Cover.Walk
