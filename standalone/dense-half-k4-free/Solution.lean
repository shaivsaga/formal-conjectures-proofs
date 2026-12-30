module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
import DHK4.Main

/-!
# Seeking the dense half in $K_4$-free graphs — Complete Pure-Kernel Solution

Proves `Arxiv.«2611.07082».k4_free_balanced_bipartition` with constant `425 / 6498`,
pure kernel proof, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

@[expose] public section

namespace Arxiv.«2611.07082»

open scoped Classical in
/-- The number of edges of `G` with both endpoints in `A`. -/
noncomputable def innerEdges {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

/--
Every $K_4$-free graph on $n$ vertices has a balanced bipartition in which each part
contains at most $425 n^2 / 6498 + o(n^2)$ edges.
-/
theorem k4_free_balanced_bipartition (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 :=
  DHK4.k4_free_balanced_bipartition_proved ε hε

end Arxiv.«2611.07082»
