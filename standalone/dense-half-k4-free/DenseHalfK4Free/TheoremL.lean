module

public import DenseHalfK4Free.LowData

/-!
# Theorem L, `m ∈ [1700/3249, 131/250]`, reduced to the one-vertex statement `BSharp`

Step 1 (both cap tables, all 92 pieces) and the pieces that follow from caps 1 and 3 are proved. What is left is `BSharp`:
one vertex above its table cap already yields a balanced split with both sides `≤ c`. On paper this is Theorem B#
(which uses T1 through `K* ≤ F̂`) plus the interval run `bv.cpp`. It is **not** proved in Lean.
-/

@[expose] public section

namespace DenseHalfK4Free

open Low

/-- **Open.** One vertex above the cap of an open table piece excludes strict failure. -/
def BSharp : Prop :=
  ∀ c ∈ [cert1, cert2], ∀ (k : ℕ) (W : WeightedK4Free k),
    (c.m0 : ℝ) ≤ W.density → W.density ≤ (c.m1 : ℝ) → ∀ v, 0 < W.w v →
      ((W.deg v < 1 / 2 ∧ ∃ p ∈ c.openL, ¬ p.Holds W v) ∨ (1 / 2 ≤ W.deg v ∧ ∃ p ∈ c.openH, ¬ p.Holds W v)) →
      ¬ W.FailsStrict (cExt : ℝ)

/-- 78 of the 92 pieces are open. -/
theorem open_pieces :
    [cert1.L.length, cert1.H.length, cert2.L.length, cert2.H.length] = [29, 17, 29, 17] ∧
    [cert1.openL.length, cert1.openH.length, cert2.openL.length, cert2.openH.length] = [23, 16, 23, 16] := by
  decide +kernel

theorem slice_excluded (hB : BSharp) {c : Cert} (hc : c ∈ [cert1, cert2]) (hok : checkCert c = true) {k : ℕ}
    (W : WeightedK4Free k) (hF : W.FailsStrict (cExt : ℝ)) (hdeg : W.HasMinDeg (dMin : ℝ))
    (h0 : (c.m0 : ℝ) ≤ W.density) (h1 : W.density ≤ (c.m1 : ℝ)) : False := by
  refine checkCert_sound hok W hdeg h0 (fun v hw hd p hp => ?_) (fun v hw hd p hp => ?_)
  · by_cases h : byCap1 p = true
    · exact byCap1_sound h W v
    · by_contra hno
      exact hB c hc k W h0 h1 v hw (Or.inl ⟨hd, p, List.mem_filter.mpr ⟨hp, by simpa using h⟩, hno⟩) hF
  · by_cases h : byCap1 p = true
    · exact byCap1_sound h W v
    by_cases h' : byCap3 c.m1 p = true
    · exact byCap3_sound h' W hF h1 hd
    · by_contra hno
      exact hB c hc k W h0 h1 v hw (Or.inr ⟨hd, p, List.mem_filter.mpr ⟨hp, by simp [h, h']⟩, hno⟩) hF

/-- **Theorem L, given `BSharp`.** -/
theorem theorem_L (hB : BSharp) {k : ℕ} (W : WeightedK4Free k) (hF : W.FailsStrict (cExt : ℝ))
    (hdeg : W.HasMinDeg (dMin : ℝ)) (h0 : (mSparse : ℝ) ≤ W.density) (h1 : W.density ≤ (mThmLHi : ℝ)) : False := by
  rcases le_total W.density ((mThmLMid : ℚ) : ℝ) with h | h
  · exact slice_excluded hB (c := cert1) (by simp) cert1_ok W hF hdeg h0 h
  · exact slice_excluded hB (c := cert2) (by simp) cert2_ok W hF hdeg h h1

end DenseHalfK4Free
