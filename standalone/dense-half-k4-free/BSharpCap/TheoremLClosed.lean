module

public import BSharpCap.LowTable
public import DenseHalfK4Free.GlobalGlue

/-!
# Theorem L without open hypotheses

`bSharp` is the statement `DenseHalfK4Free.BSharp` that `TheoremL.lean` left open, unchanged. No T1, no `B#` input is left.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace Cap

/-- **The open input of Theorem L is a theorem.** -/
theorem bSharp : BSharp := by
  intro c hc k W _ h1 v _ hv hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rcases hv with ⟨-, p, hp, hno⟩ | ⟨-, p, hp, hno⟩
    · exact good_false hF h1 v (good1L p (List.mem_filter.mp hp).1) hno
    · exact good_false hF h1 v (good1H p (List.mem_filter.mp hp).1) hno
  · rcases hv with ⟨-, p, hp, hno⟩ | ⟨-, p, hp, hno⟩
    · exact good_false hF h1 v (good2L p (List.mem_filter.mp hp).1) hno
    · exact good_false hF h1 v (good2H p (List.mem_filter.mp hp).1) hno

/-- **Theorem L.** No weighted K4-free graph of minimum degree `≥ 4c` and density in `[1700/3249, 131/250]` fails strictly at `c`. -/
theorem theorem_L_closed {k : ℕ} (W : WeightedK4Free k) (hF : W.FailsStrict (cExt : ℝ)) (hdeg : W.HasMinDeg (dMin : ℝ))
    (h0 : (mSparse : ℝ) ≤ W.density) (h1 : W.density ≤ (mThmLHi : ℝ)) : False :=
  theorem_L bSharp W hF hdeg h0 h1

/-- The conjecture is equivalent to the exclusion of `[131/250, 0.6299]`. -/
theorem exclusion_iff_middle' : Exclusion ↔ SlabExcluded (131 / 250) mThmHLo :=
  exclusion_iff_middle.trans
    ⟨fun h k W hF hd a b => h k W hF hd (le_trans (by norm_num [mSparse]) a) b,
      fun h => SlabExcluded.join (fun _ W hF hd a b => theorem_L_closed W hF hd a b) h⟩

end Cap
end DenseHalfK4Free
