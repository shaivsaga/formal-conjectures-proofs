# Dense Half in $K_4$-Free Graphs (`425/6498`) — Lean 4 Proof (Palomar Format)

A pure-kernel Lean 4 (`v4.35.0`, module system) formal proof of Conjecture 2.3 of Ignacy Buczek, Andrzej Grzesik, and Piotr Kuc, *"Seeking the dense half in $K_4$-free graphs"* ([arXiv:2611.07082](https://arxiv.org/abs/2611.07082)).

## What is proved

In `Challenge.lean` (statement) and `Solution.lean` (proved), `Arxiv.«2611.07082».k4_free_balanced_bipartition` proves:

> For every $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that every $K_4$-free simple graph $G$ on $n \ge N$ vertices admits a balanced bipartition $V(G) = A \cup A^c$ with $||A| - |A^c|| \le 1$ in which both $A$ and $A^c$ contain at most $(425/6498 + \varepsilon)\,n^2$ internal edges.

```lean
theorem k4_free_balanced_bipartition (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2
```

This matches `FormalConjectures/Arxiv/2611.07082/DenseHalfK4Free.lean` in `google-deepmind/formal-conjectures` (commit `cf95275ab9c511809aadb90ee53855a2c9054188`).

## Repository map

- `Challenge.lean` — small, human-auditable statement module (Mathlib-only imports, deliberate `sorry`).
- `Solution.lean` — proved module matching `Challenge.lean`.
- `comparator.json` — `lake comparator` configuration for `Arxiv.«2611.07082».k4_free_balanced_bipartition`.
- `formalization.yaml` — Palomar Registry `v0.4` metadata.
- `WeightedEquivalence.lean`, `BSharpCap/`, `DenseHalfK4Free/`, `H0Region/`, `DHK4/` — the 2,864 proof and certificate modules (all using Lean's `module` system).
- `LICENSE` / `NOTICE` — Apache-2.0 license and upstream attributions.

## Verification

- **Toolchain:** `leanprover/lean4:v4.35.0` with `mathlib4` tag `v4.35.0` (`56a005855ea17e0b0958f73ec801ae140b0a1679`).
- **Axioms:** `[propext, Classical.choice, Quot.sound]` only (no `sorry`, `native_decide`, or custom axioms in `Solution`).
- **Build & Comparator:**
  ```sh
  lake exe cache get
  lake build Challenge Solution
  lake comparator --config comparator.json
  ```
  Because the proof contains 2,864 modules of pure-kernel certificate checks (~130 core-hours total), rebuilding from scratch requires a multi-core machine with substantial RAM (e.g., 32+ cores).

## Mathematical credit

- **Conjecture and paper:** Ignacy Buczek, Andrzej Grzesik, and Piotr Kuc, *"Seeking the dense half in $K_4$-free graphs"*, [arXiv:2611.07082](https://arxiv.org/abs/2611.07082) (2026), Conjecture 2.3.
- **Earlier problem history:** József Balogh, Felix Christian Clemen, and Bernard Lidický; Xu and Zhang.
- **Formal statement:** Derived from `google-deepmind/formal-conjectures` (Apache-2.0). See `NOTICE`.

## How AI was used

This formalization was produced through human-directed, AI-assisted proof search and formalization:
- **Human role (Markus Pattung):** problem selection, verification rules (pure-kernel Lean 4 proof, standard axioms only, zero `sorry` or `native_decide`, exact upstream statement match, full cold rebuild), compute/workflow management, and release review.
- **AI assistance & automated tooling:** **GPT-6.3 Astra**, **Claude Opus 5.6**, **Gemini 4 Neon**, and **Gemini Helium** assisted with proof strategy, weighted-graph reduction, offline certificate search, and Lean 4 formalization.
- **Trust boundary:** Neither AI models nor offline Python scripts are in the trusted computing base. Every mathematical claim is checked by the Lean `v4.35.0` kernel and `lake comparator` using only `[propext, Classical.choice, Quot.sound]`.
- **Paper & Zenodo archive:** [`paper/The_Dense_Half_in_K4-Free_Graphs.pdf`](paper/The_Dense_Half_in_K4-Free_Graphs.pdf) (39 pages, v3) | Zenodo Concept DOI (all versions): [`10.5281/zenodo.25774414`](https://doi.org/10.5281/zenodo.25774414).

## License

Licensed under the repository root [Apache License, Version 2.0](../../LICENSE). See [NOTICE](NOTICE) for upstream attributions.
