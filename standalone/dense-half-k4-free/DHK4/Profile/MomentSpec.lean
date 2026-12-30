module

public import DHK4.Cover.Moment2
public import DHK4.Cover.Bounds
public import DHK4.Cover.Edge

@[expose] public section

namespace DHK4.Profile

open DenseHalfK4Free
open DHK4.Cover
open scoped BigOperators

/-! The frozen PROFILE interfaces for the scalar moment replay. -/

/-- The four lower bounds for the internal high cost from PROFILE section 2. -/
def HighCostLowerBoundsSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (h e G : ℝ),
    W.FailsStrict (cExt : ℝ) →
    h = W.lam → e = eps W → G = GVal W →
    0 < h → h < 1 →
    (G + (e - (h - 1 / 2)) / 2 ≤ W.wMass) ∧
    ((G + 1 / 2 + e - h * (3 / 2 - h)) / 2 ≤ W.wMass) ∧
    (h ≤ 1 / 2 → 4 * (cExt : ℝ) * (1 - h) ^ 2 ≤ W.wMass) ∧
    (1 / 2 ≤ h →
      (cExt : ℝ) + (h - 1 / 2) *
        (4 * h * ((cExt : ℝ) - e / 2) +
          2 * ((cExt : ℝ) - e / 2 - G) - 1 / 2) ≤ W.wMass)

/-- The profile upper bound U' <= U from PROFILE (6). -/
def WeightedProfileUpperSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k),
    W.FailsStrict (cExt : ℝ) →
    ∀ (P : Fin k → ℝ) (z w0 : ℝ),
      (∀ v, 0 ≤ P v ∧ P v ≤ W.w v) →
      (∀ v, W.deg v < 1 / 2 → P v = 0) →
      (z = 0 ∨ 1 ≤ z) → w0 ≤ W.wMass →
      let p := ∑ v, P v
      let I := ∑ v, P v * degH W v
      let U' := ee W.G P
      U' ≤ p ^ 2 / 3 + z * (I - 2 * tVal W * p / 3) +
        z ^ 2 * (tVal W ^ 2 / 3 - w0)

end DHK4.Profile
