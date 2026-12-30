module

public import DHK4.Cover.Bounds

/-!
# Cover/Supply.lean — statements that SUPPLY the hypotheses of `Cover/Bounds.lean`

Additive to the frozen `Bounds.lean`. Each spec is a definition, not an assumption: a seat must prove it.
-/

@[expose] public section

namespace DHK4.Cover

open DenseHalfK4Free

/-- `F = 4c - 1/4`. -/
noncomputable def FVal : ℝ := 4 * (cExt : ℝ) - 1 / 4

/-- UPPER_PROOF (3): the coordinate identities. -/
def CoordSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k), 1 / 2 < W.lam →
    W.uMass = aVal W * WCoord W + QCoord W ∧
    DVal W = CVal W + QCoord W + aVal W * (2 * WCoord W - W.lam) ∧
    DVal W = (∑ v, if W.deg v < 1 / 2 then W.w v * missDelta W v else 0) ∧
    DVal W = (∑ v, if ¬ (W.deg v < 1 / 2) then W.w v * missM W v else 0)

/-- UPPER_PROOF §2: `z ≥ 0`, from the split starting at `L/(2h)`. -/
def ZNonnegSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) → 1 / 2 < W.lam →
    4 * W.lam * CVal W + 2 * QCoord W ≤ WCoord W

/-- UPPER_PROOF §2 and (5): the lower bounds for `τ`. -/
def TauFloorSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) → 1 / 2 < W.lam → 0 < CVal W →
    (0 < QCoord W → TauGe W (aVal W + QCoord W / WCoord W)) ∧
    (QCoord W ≤ 0 → TauGe W (aVal W + QCoord W / (2 * CVal W))) ∧
    TauGe W (2 * W.uMass) ∧ TauGe W ((W.uMass - DVal W) / aVal W)

/-- UPPER_PROOF §3, sum test. -/
def SumTestSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (B : Bounds), InBounds W B → 0 < (B.l - 1 / 2) + B.s →
    ((B.l - 1 / 2) + B.s) * W.wMass ≤ B.X * B.D_hi

/-- UPPER_PROOF §3: endpoint `δ` values on a low edge sum to at least `r`. -/
def LowEdgeDeltaSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (B : Bounds) (r : ℝ), W.FailsStrict (cExt : ℝ) → InBounds W B →
    let R := B.U / B.l ^ 2
    0 < r → r < 1 / 3 → R < 1 / 2 - 3 * r / 2 →
    r / 2 - 3 * r ^ 2 / 4 + R * (1 / 2 - r) ^ 2 < (cExt : ℝ) →
    (∀ y : ℝ, 0 ≤ y → y ≤ (B.h1 - 1 / 2) + r → y / 2 - (1 - R) * y ^ 2 < (cExt : ℝ)) →
    ∀ u v, W.G.Adj u v → W.deg u < 1 / 2 → W.deg v < 1 / 2 → r ≤ missDelta W u + missDelta W v

/-- UPPER_PROOF §1 averaging, for an ARBITRARY low part `y` (`HighHalfAvgSpec` is the uniform case). -/
def HighHalfAvgGenSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (x y : Fin k → ℝ) (j : ℝ),
    (∀ v, 0 ≤ x v ∧ x v ≤ W.w v) → (∀ v, W.deg v < 1 / 2 → x v = 0) →
    (∀ v, 0 ≤ y v ∧ y v ≤ W.w v) → (∀ v, ¬ (W.deg v < 1 / 2) → y v = 0) →
    (∑ v, x v) = j → (∑ v, y v) = 1 / 2 - j → j ≤ 1 / 3 →
    ee W.G (fun v => x v + y v) ≤ j / 2 - 3 * j ^ 2 / 4 + ee W.G y

/-- UPPER_PROOF §1: the two lower bounds on `t - x` at a high vertex (they produce `j0` and `X`). -/
def RootDegreeSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (e h1 Gm : ℝ), W.FailsStrict (cExt : ℝ) →
    1 / 2 < W.lam → W.lam ≤ h1 → h1 < 1 → 2 * FVal < e → e ≤ eps W → 0 ≤ Gm → Gm ≤ GVal W →
    (∃ b : ℝ, 0 < b ∧ b + (e / 2 + FVal / 4) / b ≤ 1 / 2 - Gm / h1 ∧
      ∀ v, ¬ (W.deg v < 1 / 2) → (e / 2 + FVal / 4) / b ≤ tVal W - degH W v) ∧
    (∀ j : ℝ, 0 < j → j ≤ 1 / 3 → j / 2 - 3 * j ^ 2 / 4 + W.uMass < (cExt : ℝ) →
      ∀ v, ¬ (W.deg v < 1 / 2) → j ≤ tVal W - degH W v)

/-- PROFILE_PROOF §2 (4), which contains UPPER_PROOF §1's `g₀` test as the case `l ≥ 1/2`. -/
def SmallDeficitSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (l e E g0 p : ℝ), W.FailsStrict (cExt : ℝ) →
    0 < l → l ≤ W.lam → W.lam < 1 → 2 * FVal < e → e ≤ eps W → eps W ≤ E → 0 ≤ g0 →
    0 < p → p < 1 / 2 → p < 1 - l →
    (1 / 2 - p) ^ 2 / 4 + 2 * p * ((1 / 2 - p) / 2 + E + g0) + 2 * p ^ 2 * (1 / 2 + E) <
      4 * (cExt : ℝ) * (1 / 2 + p) ^ 2 →
    (∀ G ε : ℝ, (G = 0 ∨ G = g0) → e ≤ ε → ε ≤ E →
      0 < FVal / 4 + (ε + G) ^ 2 / (1 - l) -
        (if l < 1 / 2 then 2 * (ε / 2 - FVal / 4) * (ε + G) else 0) -
        (ε / 2 + G + FVal / 4) * G / p) →
    g0 < GVal W

/-- UPPER_PROOF §4: every admissible saving coefficient `P` feeds `ShortenSpec`.
`N` ranges over `P₁, P₂`, and `K` over `E_R, L(B)`. -/
def SavingCoeffSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (B : Bounds) (v : Fin k) (R N K P f : ℝ),
    W.FailsStrict (cExt : ℝ) → InBounds W B → ¬ (W.deg v < 1 / 2) →
    2 * B.s ≤ 1 - B.h1 → 0 < B.W_hi → B.U ≤ R * B.W_hi →
    let A := B.h1 - 1 / 2
    let n := degH W v - (W.deg v - 1 / 2)
    let Bv := degL W v
    let ell := B.s - n
    let L' := 1 / 2 - B.s
    0 ≤ ell →
    (N = ell * L' - max A ell * B.W_hi ∨
      (0 < B.s ∧ (aVal W + B.s) * WCoord W ≤ W.uMass ∧ A ≤ L' ∧
        N = ell * (L' - B.W_hi) -
          (max 0 (Real.sqrt ((A + n) * B.W_hi) - Real.sqrt (B.s * (L' - A)))) ^ 2)) →
    (K = R * (Bv - R - B.W_hi) ∨
      (2 * max A B.W_hi ≤ Bv ∧ K = Bv ^ 2 * (Bv - 2 * B.W_hi) / (4 * (Bv + 2 * B.W_hi)))) →
    (P ≤ ell * L' - B.U ∨ (P ≤ N ∧ P ≤ K)) →
    0 ≤ f → f ≤ 1 →
    f ^ 2 * P ≤ (degH W v + f * Bv) ^ 2 / 4 -
      ee W.G (fun u => if W.G.Adj v u then (if W.deg u < 1 / 2 then f * W.w u else W.w u) else 0)

end DHK4.Cover
