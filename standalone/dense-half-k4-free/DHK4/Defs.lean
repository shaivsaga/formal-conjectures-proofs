module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card

/-!
# DHK4 canonical `innerEdges` definition (disjoint namespace from `Arxiv.«2611.07082»`)

Proven definitionally equal (`rfl`) to `Arxiv.«2611.07082».innerEdges` in `DHK4/FidelityCheck.lean`.
-/

@[expose] public section

namespace DHK4

open scoped Classical in
/-- The number of edges of `G` with both endpoints in `A`. -/
noncomputable def innerEdges {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

end DHK4
