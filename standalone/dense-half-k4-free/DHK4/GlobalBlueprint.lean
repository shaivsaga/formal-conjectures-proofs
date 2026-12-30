module

public import DenseHalfK4Free.Core

/-!
# GlobalBlueprint (C0 Frozen — Complete Proof, `-DwarningAsError=true` clean)

Guillotine rectangle exclusion over `(density, lam)` with NO `HasMinDeg` hypothesis in `Rect`.
Every engine (`E0 HighCheck`, `E1 PROFILE`, `E2 COVER`, `E3 SHOULDER`) proves `Rect m0 m1 h0 h1`.
-/

@[expose] public section

namespace DHK4

open DenseHalfK4Free

/-- Exact binary64 lower density endpoint of `TheoremH` (`5673634810561351 / 2^53 ≈ 0.6299`). -/
def mThmHLoQ : ℚ := 5673634810561351 / 9007199254740992

/-- No strictly failing weighted K4-free graph lies in `[m0, m1] × [h0, h1]` (no `HasMinDeg`). -/
def Rect (m0 m1 h0 h1 : ℚ) : Prop :=
  ∀ (k : ℕ) (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) →
    (m0 : ℝ) ≤ W.density → W.density ≤ (m1 : ℝ) →
    (h0 : ℝ) ≤ W.lam → W.lam ≤ (h1 : ℝ) → False

/-- 6-line guillotine join along density `m`. -/
theorem Rect.joinM {m0 m m1 h0 h1 : ℚ} (hA : Rect m0 m h0 h1) (hB : Rect m m1 h0 h1) :
    Rect m0 m1 h0 h1 := fun k W hF hm0 hm1 hl0 hl1 =>
  (le_total W.density (m : ℝ)).elim
    (fun h => hA k W hF hm0 h hl0 hl1)
    (fun h => hB k W hF h hm1 hl0 hl1)

/-- 6-line guillotine join along low-degree mass `lam`. -/
theorem Rect.joinL {m0 m1 h0 h h1 : ℚ} (hA : Rect m0 m1 h0 h) (hB : Rect m0 m1 h h1) :
    Rect m0 m1 h0 h1 := fun k W hF hm0 hm1 hl0 hl1 =>
  (le_total W.lam (h : ℝ)).elim
    (fun hl => hA k W hF hm0 hm1 hl0 hl)
    (fun hl => hB k W hF hm0 hm1 hl hl1)

/-- Shrink a proved rectangle to any sub-rectangle. -/
theorem Rect.mono {m0 m1 m0' m1' h0 h1 h0' h1' : ℚ}
    (hR : Rect m0 m1 h0 h1)
    (hm0 : m0 ≤ m0') (hm1 : m1' ≤ m1) (hl0 : h0 ≤ h0') (hl1 : h1' ≤ h1) :
    Rect m0' m1' h0' h1' := fun k W hF a b c d =>
  hR k W hF
    ((Rat.cast_le.mpr hm0).trans a)
    (b.trans (Rat.cast_le.mpr hm1))
    ((Rat.cast_le.mpr hl0).trans c)
    (d.trans (Rat.cast_le.mpr hl1))

/-- Full open slab `[131/250, mThmHLoQ] × [0, 1]` implies `SlabExcluded` (ignoring `HasMinDeg`). -/
def OpenSlabExcluded : Prop := Rect (131 / 250) mThmHLoQ 0 1

/-- Master obligations structure (compiles cleanly under `-DwarningAsError=true`). -/
structure Obligations : Prop where
  /-- E0 HighCheck ends: `λ ∈ [0, 175/1024]` and `λ ∈ [983/1024, 1]` on full open density slab. -/
  e0_low : Rect (131 / 250) mThmHLoQ 0 (175 / 1024)
  e0_top : Rect (131 / 250) mThmHLoQ (983 / 1024) 1
  /-- Remaining middle band `λ ∈ [175/1024, 983/1024]`, assembled by guillotine joins of E1/E2/E3/E0-rim. -/
  middle_band : Rect (131 / 250) mThmHLoQ (175 / 1024) (983 / 1024)

theorem Obligations.openSlab (O : Obligations) : OpenSlabExcluded :=
  (O.e0_low.joinL O.middle_band).joinL O.e0_top

end DHK4
