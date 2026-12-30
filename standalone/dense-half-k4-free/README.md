# Dense Half in $K_4$-Free Graphs (`425/6498`) — Lean 4 Proof

A pure-kernel Lean 4 formal proof of Conjecture 2.3 of Ignacy Buczek, Andrzej Grzesik, and Piotr Kuc, *"Seeking the dense half in $K_4$-free graphs"* ([arXiv:2611.07082](https://arxiv.org/abs/2611.07082)).

## What is proved

In `Solution.lean`, the theorem `Arxiv.«2611.07082».k4_free_balanced_bipartition` proves:

> For every $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that every $K_4$-free simple graph $G$ on $n \ge N$ vertices admits a balanced bipartition $V(G) = A \cup A^c$ with $||A| - |A^c|| \le 1$ in which both $A$ and $A^c$ contain at most $(425/6498 + \varepsilon)\,n^2$ internal edges.

```lean
theorem k4_free_balanced_bipartition (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2
```

This matches the statement and `innerEdges` definition in `google-deepmind/formal-conjectures` (`FormalConjectures/Arxiv/2611.07082/DenseHalfK4Free.lean`, commit `cf95275ab9c511809aadb90ee53855a2c9054188`) identically (`pp.all` SHA-256 `c05803cdf2b825a1c5651e53fcd7e41eea528d733958d1528c8401317aeb6bb4`).

## Verification summary

- **Exact versions:**
  - Lean: `leanprover/lean4:v4.34.1` (commit `5045d0056413266e57c625dcd7c365b10e377c52`)
  - Mathlib: `leanprover-community/mathlib4` tag `v4.34.1` (commit `d13f23b723b8a846827a245b89c10fc7d3f11612`)
  - Upstream statement pin: `google-deepmind/formal-conjectures` commit `cf95275ab9c511809aadb90ee53855a2c9054188`
- **Scope:** 2,864 transitive Lean modules plus `Solution.lean` (`320.74 MiB` total).
- **Axioms:** Only the standard three Lean axioms `[propext, Classical.choice, Quot.sound]`. Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `bv_decide`, `unsafe`, or metaprogramming hacks.
- **Cold rebuild receipt (`v4.34.1`):** Rebuilt from zero `.olean` files on 2026-12-29 (`18,029.3 s` / ~5.0 hours across 26 parallel workers on a 32-core / 256 GiB Linux host) with `-DwarningAsError=true`, followed by `leanchecker` on `Solution`, `DHK4.Main`, and 546 non-leaf modules (0 failures). See `receipts/clean_rebuild_receipt.json` and `receipts/REPO_SHA256SUMS.txt`.
- **Independent `v4.35.0` replay & external kernel (`con-ron --verified`):** Rebuilt all `2,864 / 2,864` modules on `leanprover/lean4:v4.35.0` (`16,612.03 s` / ~4.6 hours, 3-line compatibility patch), passed `leanchecker Solution` (`5.34 s`), exported `350,001` declarations via `leanexport` (`66.95 s`, `1.68 GB` ndjson), and passed independent verification with `con-ron --verified` (`349,026 / 349,026` checks, `accepted 350,001 declarations`, `9,673.23 s`, exit 0) with byte-identical `pp.all` and `innerEdges` hashes. See `receipts/stage2_v435_con_ron_receipt.json`.

## How to check it

Because the proof contains 2,864 modules of pure-kernel rational/integer certificate checks (~130 core-hours total), rebuilding from scratch requires a multi-core machine with substantial RAM (e.g., 32 cores and 64–256 GiB RAM for a ~5-hour cold build; a smaller machine will take proportionally longer).

1. Install `elan` (the Lean toolchain manager). `lean-toolchain` pins `leanprover/lean4:v4.34.1`.
2. Verify source integrity:
   ```sh
   sha256sum -c receipts/REPO_SHA256SUMS.txt
   ```
3. Download prebuilt Mathlib `.olean` caches:
   ```sh
   lake exe cache get
   ```
4. Build the target module:
   ```sh
   lake build Solution
   ```
5. Check the axioms used by `Arxiv.«2611.07082».k4_free_balanced_bipartition`:
   ```sh
   lake env lean --stdin <<'EOF'
   import Solution
   #print axioms Arxiv.«2611.07082».k4_free_balanced_bipartition
   EOF
   ```
   Expected output:
   ```text
   'Arxiv.«2611.07082».k4_free_balanced_bipartition' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
6. Optional independent kernel check on the built `Solution` module:
   ```sh
   lake env leanchecker Solution
   ```

## Mathematical credit

- **Conjecture and paper:** Ignacy Buczek, Andrzej Grzesik, and Piotr Kuc, *"Seeking the dense half in $K_4$-free graphs"*, [arXiv:2611.07082](https://arxiv.org/abs/2611.07082) (2026), Conjecture 2.3 (which proved $0.0671\,n^2 + o(n^2)$ and gave the $425/6498$ lower-bound construction).
- **Earlier problem history:** József Balogh, Felix Christian Clemen, and Bernard Lidický (original problem and $n^2/16$ conjecture); Xu and Zhang (disproof of $n^2/16$ and $0.074\,n^2$ upper bound).
- **Formal statement:** Derived from `google-deepmind/formal-conjectures` (`FormalConjectures/Arxiv/2611.07082/DenseHalfK4Free.lean`, Apache-2.0). See `NOTICE`.

## How AI was used

This formalization was produced through a human-directed, multi-agent AI workflow:
- **Human role (Markus Pattung):** problem selection, verification rules (pure-kernel Lean 4 proof, standard axioms only, zero `sorry` or `native_decide`, exact match to the upstream `formal-conjectures` statement, and full cold rebuild from zero `.olean` files), compute/workflow management, and release review.
- **AI models & automated tooling:** **GPT-6.3 Astra**, **Claude Opus 5.6**, **Gemini 4 Neon**, and **Gemini Helium** helped discover the proof strategy, develop the weighted-graph reduction and guillotine rectangle decomposition (`E0`, `PROFILE`, `COVER`, `SHOULDER`, `H0Region`, `BSharpCap`), write offline Python search and emission scripts to find the rational/integer certificate trees, and write and verify the 2,865 Lean 4 modules.
- **Trust boundary:** Neither the AI models nor the offline Python search scripts are part of the trusted computing base. Every mathematical claim in `Arxiv.«2611.07082».k4_free_balanced_bipartition` is mechanically checked by the Lean kernel (`-DwarningAsError=true`), `leanchecker`, and the independent `con-ron --verified` kernel using only `[propext, Classical.choice, Quot.sound]`.

- **Paper:** [`paper/The_Dense_Half_in_K4-Free_Graphs.pdf`](paper/The_Dense_Half_in_K4-Free_Graphs.pdf) (LaTeX source: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib)).
- **Palomar status:** Not submitted.

## License

Licensed under the repository root [Apache License, Version 2.0](../../LICENSE). See [NOTICE](NOTICE) for upstream attributions (`google-deepmind/formal-conjectures`, Mathlib, and Lean 4).
