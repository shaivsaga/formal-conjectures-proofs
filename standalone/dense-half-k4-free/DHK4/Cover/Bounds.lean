module

public import DenseHalfK4Free.Core

/-!
# Cover/Bounds.lean (C0 Frozen Interface)

Shared cell bounds, graph coordinates (`u, v, w, D, W, Q, tau, M, delta`), and `*`-marked
interface statements so Seats 1 (`C2` Walk), 2 (`C3` Dual), 3 (`C4` Edge+Check), and 5 (`C6` Shoulder)
prove in parallel with ZERO `.olean` waits on each other.
-/

@[expose] public section

namespace DHK4.Cover

open DenseHalfK4Free

/-- Rational cell bounds for `COVER` (`UPPER_PROOF.md §§1–6`), all parameters in ℝ. -/
structure Bounds where
  l : ℝ
  h1 : ℝ
  e : ℝ
  E : ℝ
  g0 : ℝ
  G_lo : ℝ
  G_hi : ℝ
  W_hi : ℝ
  w_lo : ℝ
  U : ℝ
  u_lo : ℝ
  D_hi : ℝ
  j0 : ℝ
  X : ℝ
  s : ℝ

/-- Convenience quantities attached to a weighted K4-free graph `W` (`UPPER_PROOF.md §§1–2`). -/
noncomputable def eps {k : ℕ} (W : WeightedK4Free k) : ℝ := W.density - 1 / 2
noncomputable def aVal {k : ℕ} (W : WeightedK4Free k) : ℝ := W.lam - 1 / 2
noncomputable def tVal {k : ℕ} (W : WeightedK4Free k) : ℝ := 1 - W.lam
noncomputable def CVal {k : ℕ} (W : WeightedK4Free k) : ℝ := (cExt : ℝ) - eps W / 2
noncomputable def GVal {k : ℕ} (W : WeightedK4Free k) : ℝ :=
  ∑ v : Fin k, if W.deg v < 1 / 2 then W.w v * (1 / 2 - W.deg v) else 0
noncomputable def ZVal {k : ℕ} (W : WeightedK4Free k) : ℝ :=
  ∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v * (W.deg v - 1 / 2) else 0
noncomputable def DVal {k : ℕ} (W : WeightedK4Free k) : ℝ := W.lam * tVal W - W.vMass
noncomputable def WCoord {k : ℕ} (W : WeightedK4Free k) : ℝ := 1 / 2 + (W.wMass - (cExt : ℝ)) / aVal W
noncomputable def QCoord {k : ℕ} (W : WeightedK4Free k) : ℝ := CVal W - GVal W

/-- High-vertex missing low mass `M(y) = h - d_L(y)` and low-vertex missing high mass `δ(y) = t - d_H(y)`. -/
noncomputable def degL {k : ℕ} (W : WeightedK4Free k) (v : Fin k) : ℝ :=
  ∑ u : Fin k, if W.G.Adj v u ∧ W.deg u < 1 / 2 then W.w u else 0
noncomputable def degH {k : ℕ} (W : WeightedK4Free k) (v : Fin k) : ℝ :=
  ∑ u : Fin k, if W.G.Adj v u ∧ ¬ (W.deg u < 1 / 2) then W.w u else 0
noncomputable def missM {k : ℕ} (W : WeightedK4Free k) (v : Fin k) : ℝ := W.lam - degL W v
noncomputable def missDelta {k : ℕ} (W : WeightedK4Free k) (v : Fin k) : ℝ := tVal W - degH W v

/-- Integral vertex cover predicate on `L = {d < 1/2}` and its minimum weight `τ`. -/
def IsLowCover {k : ℕ} (W : WeightedK4Free k) (S : Finset (Fin k)) : Prop :=
  (∀ v ∈ S, W.deg v < 1 / 2) ∧
  (∀ u v, W.G.Adj u v → W.deg u < 1 / 2 → W.deg v < 1 / 2 → u ∈ S ∨ v ∈ S)

noncomputable def coverWeight {k : ℕ} (W : WeightedK4Free k) (S : Finset (Fin k)) : ℝ :=
  ∑ v ∈ S, W.w v

/-- `τ ≥ k0` expressed without `sInf`: every integral vertex cover of `L` has weight at least `k0`. -/
def TauGe {k : ℕ} (W : WeightedK4Free k) (k0 : ℝ) : Prop :=
  ∀ S : Finset (Fin k), IsLowCover W S → k0 ≤ coverWeight W S

/-- Heavy-miss integral `b_H = ∫_{M ≥ h/3} M` over `H`. -/
noncomputable def bHeavy {k : ℕ} (W : WeightedK4Free k) : ℝ :=
  ∑ v : Fin k, if ¬ (W.deg v < 1 / 2) ∧ W.lam / 3 ≤ missM W v then W.w v * missM W v else 0

/-- Cell membership predicate for `Bounds`. -/
structure InBounds {k : ℕ} (W : WeightedK4Free k) (B : Bounds) : Prop where
  h_lo : B.l ≤ W.lam
  h_hi : W.lam ≤ B.h1
  h_half : 1 / 2 < B.l
  h_lt_one : B.h1 < 1
  e_lo : B.e ≤ eps W
  e_hi : eps W ≤ B.E
  G_lo : B.G_lo ≤ GVal W
  G_hi : GVal W ≤ B.G_hi
  W_hi : WCoord W ≤ B.W_hi
  w_lo : B.w_lo ≤ W.wMass
  u_hi : W.uMass ≤ B.U
  u_lo : B.u_lo ≤ W.uMass
  D_hi : DVal W ≤ B.D_hi
  tx_lo : ∀ v : Fin k, ¬ (W.deg v < 1 / 2) → B.j0 ≤ tVal W - degH W v
  x_hi : ∀ v : Fin k, ¬ (W.deg v < 1 / 2) → degH W v ≤ B.X
  tau_lo : TauGe W (aVal W + B.s)

/-! ### Frozen `*`-marked Seat Interface Specifications -/

/-- **Seat 1 (`C2` Walk):** `walk_refutes*` — `UPPER_PROOF.md §3` walk test refutes `τ ≤ k_cap` and `b_H ≤ b_hi`. -/
def WalkRefutesSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (B : Bounds) (k_cap b_hi : ℝ),
    W.FailsStrict (cExt : ℝ) → InBounds W B →
    0 < k_cap → k_cap < B.l / 3 → B.l / 3 ≤ 1 / 2 - B.j0 → 1 / 2 - B.j0 < B.l →
    33 / 100 ≤ B.l - k_cap → 0 ≤ b_hi → b_hi ≤ B.D_hi → B.U < (cExt : ℝ) →
    B.D_hi / (B.l - k_cap) < 1 / 2 →
    let L := B.l - k_cap
    let mStar := 1 / 2 - B.j0
    let mu := B.D_hi / L
    let F : ℝ := 4 * (cExt : ℝ) - 1 / 4
    let J0 := min (2 * B.l ^ 2 / 9) (mStar * (B.l - mStar))
    let P0 := (1 - mu) * min ((B.l / 3 - k_cap) * (2 * B.l / 3)) ((mStar - k_cap) * (B.l - mStar)) / (4 * (B.h1 - k_cap))
    let Ahi := b_hi * (2 * B.D_hi - b_hi) / (2 * J0)
    let eta := (max 0 (B.D_hi - P0)) ^ 2 / J0
    let z0 := F / 2 - eta
    let B2 := max 0 (mu * (1 - mu) / 4 - Ahi + eta)
    0 < z0 → Ahi < (cExt : ℝ) → (1 - B.l) ^ 2 ≤ 16 * (B.w_lo - Ahi) →
    (L < 1 / 2 →
      let d := L - 1 / 4
      F / 2 + B.D_hi ≤ d / 2 ∧ (max 0 (B.U / (2 * k_cap) - d)) ^ 2 < d ^ 2 + F / 4 - Ahi) →
    B.w_lo + B.E / 2 - F + mu ^ 2 / 4 + B2 + z0 - Real.sqrt (z0 * (z0 + 2 * B2)) <
      8 * (B.w_lo - Ahi) ^ 2 / (1 - B.l) ^ 2 →
    (∃ S : Finset (Fin k), IsLowCover W S ∧ coverWeight W S ≤ k_cap) →
    bHeavy W ≤ b_hi → False

/-- **Seat 1 (`C2` Rounded):** `rounded_refutes*` — `UPPER_PROOF.md §3` / `S550 §5` threshold rounding test. -/
def RoundedRefutesSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (B : Bounds) (k_lo B0 : ℝ),
    W.FailsStrict (cExt : ℝ) → InBounds W B →
    0 < k_lo → TauGe W k_lo → B.U < (cExt : ℝ) →
    (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v * min 1 (missM W v / k_lo) else 0) ≤ B0 →
    B0 ≤ 183 / 1000 →
    let R := B.U / B.l ^ 2
    let A := B.h1 - 1 / 2
    let a0 := B.l - 1 / 2
    0 < 1 / 2 - 4 * B0 / 3 - R - k_lo / (4 * B.h1) →
    B0 / 2 - 2 * B0 ^ 2 / 3 + (1 / 2 - B0) ^ 2 * R - (1 / 2 - B0) * B0 * k_lo / (2 * B.h1) < (cExt : ℝ) →
    (∀ b : ℝ, (b = 0 ∨ b = B0) →
      let y := A + b
      y * (1 / 2 - y) + (A - a0) * max 0 (2 * y - 1 / 2) + y ^ 2 * R +
        (B0 - b) ^ 2 + max 0 (B0 - 2 * b - a0) * B.D_hi / B.l < (cExt : ℝ)) →
    False

/-- **Seat 3 (`C4` Edge):** `high_half_avg*` — `UPPER_PROOF.md:97–104` low-pivot averaging (`j/2 - 3j^2/4 + u`). -/
def HighHalfAvgSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (x : Fin k → ℝ) (j : ℝ),
    (∀ v, 0 ≤ x v ∧ x v ≤ W.w v) →
    (∀ v, W.deg v < 1 / 2 → x v = 0) →
    (∑ v, x v) = j → 0 ≤ j → j ≤ 1 / 3 →
    W.lam ≥ 1 / 2 - j →
    ee W.G (fun v => x v + (if W.deg v < 1 / 2 then ((1 / 2 - j) / W.lam) * W.w v else 0)) ≤
      j / 2 - 3 * j ^ 2 / 4 + ((1 / 2 - j) / W.lam) ^ 2 * W.uMass

/-- **Seat 3 (`C4` Edge):** `edge_test*` — `UPPER_PROOF.md:166–167` (`u ≤ a*D/r + D`, BOTH charts, requires `1/2 ≤ W.lam`!). -/
def EdgeTestSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (r : ℝ),
    1 / 2 ≤ W.lam → 0 < r →
    (∀ u v, W.G.Adj u v → W.deg u < 1 / 2 → W.deg v < 1 / 2 → r ≤ missDelta W u + missDelta W v) →
    W.uMass ≤ aVal W * DVal W / r + DVal W

/-- **Seat 2 (`C3` Dual):** `cover_price*` — `UPPER_PROOF.md (4)`: for every low profile `P` of mass `b ≥ a`,
    `∫_P d_L - (a/b) e(P) ≤ b W` and `u - e(L - P) ≤ max(a, |P|) W`. -/
def CoverPriceSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (P : Fin k → ℝ),
    W.FailsStrict (cExt : ℝ) → 1 / 2 < W.lam →
    (∀ v, 0 ≤ P v ∧ P v ≤ W.w v) →
    (∀ v, ¬ (W.deg v < 1 / 2) → P v = 0) →
    let b := ∑ v, P v
    (aVal W ≤ b → (∑ v, P v * degL W v) - (aVal W / b) * ee W.G P ≤ b * WCoord W) ∧
    W.uMass - ee W.G (fun v => if W.deg v < 1 / 2 then W.w v - P v else 0) ≤ max (aVal W) b * WCoord W

/-- **Seat 2 (`C3` Dual) / Seat 3 (`C4`):** `price_test*` — `UPPER_PROOF.md §3` price test (`(r/2) min(1, (a0+s)/a0) ≤ W - 3a/4`).
    Fixed from v1: uses `s` with `TauGe W (aVal W + s)` matching `UPPER_PROOF.md:184` (`min(1,(a+s)/a) ≥ min(1,(a0+s)/a0)`). -/
def PriceTestSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (B : Bounds) (r s : ℝ),
    W.FailsStrict (cExt : ℝ) → InBounds W B →
    0 < r → 0 < (B.l - 1 / 2) + s → TauGe W (aVal W + s) → B.U < (cExt : ℝ) →
    3 * ((B.h1 - 1 / 2) + r) ≤ 2 * (1 - B.h1) →
    (∀ u v, W.G.Adj u v → W.deg u < 1 / 2 → W.deg v < 1 / 2 → r ≤ missDelta W u + missDelta W v) →
    (r / 2) * min 1 (((B.l - 1 / 2) + s) / (B.l - 1 / 2)) ≤ WCoord W - 3 * aVal W / 4

/-- **Seat 2 (`C3` Dual):** `saving_base*` — `UPPER_PROOF.md §4 (6)` local neighborhood saving bound
    feeding `ShortenSpec`. For any high root `v` and minimum cover weight `σ` of `J = N(v) ∩ L`
    with `b' = min(σ, Bv / 2)`, `(xv + f Bv)^2 / 4 - e(P_f) ≥ f^2 (b'(Bv - b') - e(J))`. -/
def SavingBaseSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (v : Fin k) (σ f : ℝ),
    ¬ (W.deg v < 1 / 2) → 0 ≤ f → f ≤ 1 →
    (∀ S : Finset (Fin k),
      (∀ u ∈ S, W.G.Adj v u ∧ W.deg u < 1 / 2) →
      (∀ x y, W.G.Adj x y → W.G.Adj v x → W.G.Adj v y → W.deg x < 1 / 2 → W.deg y < 1 / 2 → x ∈ S ∨ y ∈ S) →
      σ ≤ coverWeight W S) →
    let xv := degH W v
    let Bv := degL W v
    let b' := min σ (Bv / 2)
    let eJ := ee W.G (fun u => if W.G.Adj v u ∧ W.deg u < 1 / 2 then W.w u else 0)
    f ^ 2 * (b' * (Bv - b') - eJ) ≤
      (xv + f * Bv) ^ 2 / 4 -
        ee W.G (fun u => if W.G.Adj v u then (if W.deg u < 1 / 2 then f * W.w u else W.w u) else 0)

/-- **Seat 2 (`C3` Dual):** `shorten*` — `UPPER_PROOF.md (8)` rational shortening bound `T(v) ≤ T*(v)`. -/
def ShortenSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (B : Bounds) (r D1 η P_save : ℝ) (v : Fin k),
    W.FailsStrict (cExt : ℝ) → InBounds W B →
    ¬ (W.deg v < 1 / 2) →
    let xv := degH W v
    let Bv := degL W v
    let F : ℝ := 4 * (cExt : ℝ) - 1 / 4
    let d' := r - xv
    let y := if d' = 0 then 0 else P_save * d' ^ 2 / (((1 + η) ^ 2 / (4 * η)) * D1 * Bv ^ 2 + (1 + η) * P_save * d')
    0 < r → r < 1 / 2 → xv ≤ r →
    (B.E / 2 - F) * (1 - 2 * r) < F * r ^ 2 →
    0 < D1 → B.E - 2 * F * (1 - r) ≤ D1 →
    0 < η → 0 ≤ P_save →
    (∀ f : ℝ, 0 ≤ f → f ≤ 1 →
      f ^ 2 * P_save ≤ (xv + f * Bv) ^ 2 / 4 -
        ee W.G (fun u => if W.G.Adj v u then (if W.deg u < 1 / 2 then f * W.w u else W.w u) else 0)) →
    (∑ u, if W.G.Adj v u ∧ ¬ (W.deg u < 1 / 2) then W.w u * (W.deg u - 1 / 2) else 0) ≤
      (eps W / 2 - F * (1 - r) ^ 2) + GVal W * d' / Bv - (eps W + GVal W / Bv) * y

/-- **Seat 2 (`C3` Dual):** `sign_leaf_false*` — `UPPER_PROOF.md §§4–5` + `SATURATED.md` dual integration `∫_H Ψ(T) ≤ 0`.
    Use `φ = id` for `V`/`Vx` leaves and the clamp to `[-(A+s), A+s]` for `Vc` leaves. -/
def SignLeafFalseSpec : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (B : Bounds) (α β p_mul γ : ℝ)
    (Tstar : Fin k → ℝ) (φ : ℝ → ℝ),
    W.FailsStrict (cExt : ℝ) → InBounds W B →
    0 ≤ α → 0 ≤ β → 0 ≤ p_mul →
    (∀ a b : ℝ, 0 ≤ a + b → 0 ≤ φ a + φ b) →
    γ ≤ (2 * α * W.wMass + β * ZVal W) / tVal W →
    (∀ v, ¬ (W.deg v < 1 / 2) → 0 ≤ Tstar v) →
    (∀ v, ¬ (W.deg v < 1 / 2) →
      (∑ u, if W.G.Adj v u ∧ ¬ (W.deg u < 1 / 2) then W.w u * (W.deg u - 1 / 2) else 0) ≤ Tstar v) →
    (∀ v, ¬ (W.deg v < 1 / 2) →
      let xv := degH W v
      let Yv := W.deg v - 1 / 2
      let nv := xv - Yv
      let coeff := 1 + p_mul * Yv * φ (2 * nv + (B.h1 - 1 / 2) - B.s)
      0 < xv * Yv - α * xv - β * Yv + γ ∧
      0 < xv * Yv - α * xv - β * Yv + γ - coeff * Tstar v) →
    False

end DHK4.Cover
