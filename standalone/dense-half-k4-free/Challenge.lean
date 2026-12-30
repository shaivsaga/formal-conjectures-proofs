/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

/-!
# Seeking the dense half in $K_4$-free graphs

A bipartition $A \cup B$ of the vertices of a graph is *balanced* if $||A| - |B|| \le 1$. Let
$D(G)$ be the minimum, over all balanced bipartitions $A \cup B$ of $G$, of the larger of the
numbers of edges inside $A$ and inside $B$. Balogh, Clemen and Lidický conjectured that
$D(G) \le n^2 / 16$ for every $K_4$-free graph $G$ on $n$ vertices, which Xu and Zhang disproved.
Buczek, Grzesik and Kuc ([arXiv:2611.07082](https://arxiv.org/abs/2611.07082)) proved
$D(G) \le 0.0671\,n^2 + o(n^2)$, constructed $K_4$-free graphs with $D(G) = 425\,n^2 / 6498$,
and conjectured (Conjecture 2.3) that this constant is optimal.

This Challenge module matches `FormalConjectures/Arxiv/2611.07082/DenseHalfK4Free.lean` from
`google-deepmind/formal-conjectures` (commit `cf95275ab9c511809aadb90ee53855a2c9054188`).
-/

@[expose] public section

namespace Arxiv.«2611.07082»

open scoped Classical in
/-- The number of edges of `G` with both endpoints in `A`. -/
noncomputable def innerEdges {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

/--
Conjecture 2.3 of Buczek, Grzesik and Kuc (arXiv:2611.07082): every $K_4$-free graph on $n$
vertices has a balanced bipartition in which each part contains at most
$425\,n^2 / 6498 + o(n^2)$ edges.
-/
theorem k4_free_balanced_bipartition (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
  sorry

end Arxiv.«2611.07082»
