module

public import DenseHalfK4Free.UpstreamBridge
public import DenseHalfK4Free.TheoremH
public import DenseHalfK4Free.TheoremL
public import DenseHalfK4Free.CodegreeCut

/-!
# Assembly: from the open slots to the verbatim upstream statement

`GlobalSlabAtlas` lists exactly what is still missing. The sparse range, the minimum degree reduction and Theorem H
are proved and therefore are not fields any more.
-/

@[expose] public section

namespace DenseHalfK4Free

open DHK4

/-- No strictly failing weighting of minimum degree `≥ 4c` has density in `[lo, hi]`. -/
def SlabExcluded (lo hi : ℚ) : Prop :=
  ∀ (k : ℕ) (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) → W.HasMinDeg (dMin : ℝ) →
    (lo : ℝ) ≤ W.density → W.density ≤ (hi : ℝ) → False

theorem SlabExcluded.join {lo mid hi : ℚ} (h1 : SlabExcluded lo mid) (h2 : SlabExcluded mid hi) :
    SlabExcluded lo hi := fun k W hF hd a b =>
  (le_total W.density (mid : ℝ)).elim (fun h => h1 k W hF hd a h) fun h => h2 k W hF hd h b

/-- Every slot is an open statement about all weighted K4-free graphs. None is proved in Lean. -/
structure GlobalSlabAtlas : Prop where
  bSharp : BSharp
  slab_524_530 : SlabExcluded (131 / 250) (530 / 1000)
  slab_535 : SlabExcluded (530 / 1000) (535 / 1000)
  slab_540 : SlabExcluded (535 / 1000) (540 / 1000)
  slab_545 : SlabExcluded (540 / 1000) (545 / 1000)
  slab_550 : SlabExcluded (545 / 1000) (550 / 1000)
  slab_555 : SlabExcluded (550 / 1000) (555 / 1000)
  slab_560 : SlabExcluded (555 / 1000) (560 / 1000)
  slab_565 : SlabExcluded (560 / 1000) (565 / 1000)
  slab_570 : SlabExcluded (565 / 1000) (570 / 1000)
  slab_575 : SlabExcluded (570 / 1000) (575 / 1000)
  slab_580 : SlabExcluded (575 / 1000) (580 / 1000)
  slab_585 : SlabExcluded (580 / 1000) (585 / 1000)
  slab_590 : SlabExcluded (585 / 1000) (590 / 1000)
  slab_595 : SlabExcluded (590 / 1000) (595 / 1000)
  slab_600 : SlabExcluded (595 / 1000) (600 / 1000)
  slab_605 : SlabExcluded (600 / 1000) (605 / 1000)
  slab_6103 : SlabExcluded (605 / 1000) (6103 / 10000)
  wave6UpperRim : SlabExcluded (6103 / 10000) (63 / 100)

/-- The conjecture is equivalent to the exclusion of the one open density range `[8c, 0.6299]`. -/
theorem exclusion_iff_middle : Exclusion ↔ SlabExcluded mSparse mThmHLo := by
  refine ⟨fun h k W hF hd _ _ => h k W hF hd, fun h k W hF hd => ?_⟩
  rcases le_total W.density ((mSparse : ℚ) : ℝ) with h0 | h0
  · exact piece0_sparse W hF h0
  rcases le_total W.density ((mThmHLo : ℚ) : ℝ) with h1 | h1
  · exact h k W hF hd h0 h1
  · exact theorem_H W hF h1

theorem GlobalSlabAtlas.exclusion (A : GlobalSlabAtlas) : Exclusion := by
  have hL : SlabExcluded mSparse (131 / 250) := fun k W hF hd a b => theorem_L A.bSharp W hF hd a b
  have hmid : SlabExcluded mSparse (63 / 100) :=
    ((((((((((((((((((hL.join A.slab_524_530).join A.slab_535).join A.slab_540).join A.slab_545).join
      A.slab_550).join A.slab_555).join A.slab_560).join A.slab_565).join A.slab_570).join A.slab_575).join
      A.slab_580).join A.slab_585).join A.slab_590).join A.slab_595).join A.slab_600).join A.slab_605).join
      A.slab_6103).join A.wave6UpperRim)
  refine exclusion_iff_middle.mpr fun k W hF hd a b => hmid k W hF hd a (b.trans ?_)
  exact_mod_cast mThmHLo_bounds.2.2.le

/-- **Assembly.** The conclusion is verbatim the upstream `k4_free_balanced_bipartition`. -/
theorem k4_free_balanced_bipartition_of_atlas (A : GlobalSlabAtlas) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 :=
  k4_free_balanced_bipartition_of_exclusion A.exclusion ε hε

end DenseHalfK4Free
