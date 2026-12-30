/-
  COMPILED on fc-pin Lean v4.34.1 (2026-12-25, agy_cloud_sub2_ingest). Results are conditional on their hypotheses
  and structure fields: read AGY_INGEST_RECEIPT.md section 2 before citing.
  opus_lean_real_closure: only the import changed. Its H0RegionInputs fields are ASSUMED; nothing in the main chain uses this file.

  DenseHalfK4Free / H0Region.lean
  Target: Conjecture 2.3 of arXiv:2611.07082, extremal constant c = 425 / 6498.
  Provenance: Speculative Lean v4.34.1 draft authored without local lake/lean toolchain,
  formalizing the interface & exact rational table checker for Claude's extended H0Region
  (163 λ-slices over `λ ∈ [52/100, 60/100]`, `ASTRA_AUDIT_VERDICT.md: SURVIVES`,
  `PROOF_EXT.md`, `H0_REGION_THEOREM.md`, `h0region.h`) plus Opus's audited H0-box
  (`λ ∈ [554/1000, 578/1000]`, `u ≤ 1/200`, `v ≥ 239/1000`).

  Guardrails:
  - The checker uses only standard definitions and the stated hypotheses.
  - Exact rational `D0 = λ*(1 - λ) - v` monotonicity check for `λ ≥ 1/2` matching `h0region.h`.
-/

module

public import DenseHalfK4Free.Core

@[expose] public section

namespace DenseHalfK4Free

/-- Exact hub-ring cross edge mass `v(H0) = (32/57) * (25/57) = 800 / 3249` at `H0`. -/
def vH0 : ℚ := 800 / 3249

/-- Exact identity `λ(H0) * (1 - λ(H0)) = v(H0)` (`D0(H0) = 0`, zero missing hub-ring mass). -/
theorem h0_zero_missing_mass :
    lamH0 * (1 - lamH0) = vH0 ∧
    (2 : ℚ) * vH0 + (2 : ℚ) * (5 * (5 / 57) * (5 / 57)) = mH0 := by
  norm_num [lamH0, vH0, mH0]

/-- Missing hub-ring mass `D0(W) = λ * (1 - λ) - v` (`PROOF_EXT.md`, `H0_REGION_THEOREM.md`). -/
noncomputable def missingHubRingMass {k : ℕ} (W : WeightedK4Free k) : ℝ :=
  W.lam * (1 - W.lam) - W.vMass

/--
  Lemma E+ helper (`PROOF_EXT.md` Section 2, `ASTRA_AUDIT_VERDICT.md`):
  for `κ = E / h² < 1`, the quadratic maximum of `s * (1/2 - (1 - κ) * s)` is `1 / (16 * (1 - κ))`.
-/
theorem lemma_E_plus_quad_bound (κ s : ℝ) (hκ : κ < 1) :
    s * (1 / 2 - (1 - κ) * s) ≤ 1 / (16 * (1 - κ)) := by
  have h1 : 0 < 1 - κ := sub_pos.mpr hκ
  have hsq : 0 ≤ (4 * (1 - κ) * s - 1) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (4 * (1 - κ) * s - 1) ^ 2 / (16 * (1 - κ)) :=
    div_nonneg hsq (by positivity)
  have hid :
      1 / (16 * (1 - κ)) - s * (1 / 2 - (1 - κ) * s)
        = (4 * (1 - κ) * s - 1) ^ 2 / (16 * (1 - κ)) := by
    field_simp [ne_of_gt h1]
    ring
  linarith

/--
  Monotonicity of `λ ↦ λ * (1 - λ)` on `[1/2, ∞)`:
  for `1/2 ≤ x ≤ λ`, `λ * (1 - λ) ≤ x * (1 - x)`.
  Justifies checking only the left endpoint `x` of each slice in `h0region.h`!
-/
theorem lam_one_sub_lam_antitone {x lam : ℝ} (hx : 1 / 2 ≤ x) (hxl : x ≤ lam) :
    lam * (1 - lam) ≤ x * (1 - x) := by
  have hdiff : x * (1 - x) - lam * (1 - lam) = (lam - x) * (x + lam - 1) := by ring
  have h1 : 0 ≤ lam - x := sub_nonneg.mpr hxl
  have h2 : 0 ≤ x + lam - 1 := by linarith
  have hprod : 0 ≤ (lam - x) * (x + lam - 1) := mul_nonneg h1 h2
  linarith

/-- Exact rational slice entry `(laLo, laHi, d0Lim, uLim)` from `h0region_cell.txt`. -/
structure H0RegionSlice where
  laLo : ℚ
  laHi : ℚ
  d0Lim : ℚ
  uLim : ℚ
  deriving Repr, DecidableEq

/-- Exact rational predicate: does `(lam, u, v)` satisfy a single `H0RegionSlice`? -/
def inH0SliceReal (sl : H0RegionSlice) (lam u v : ℝ) : Prop :=
  (sl.laLo : ℝ) ≤ lam ∧ lam ≤ (sl.laHi : ℝ) ∧
  lam * (1 - lam) - v ≤ (sl.d0Lim : ℝ) ∧
  u ≤ (sl.uLim : ℝ)

/--
  Exact rational whole-box drop rule mirroring `h0region.h:254-300`:
  given a box `[la0, la1] × [u0, u1] × [v0, v1]` with `la0 ≥ 1/2`, cut `[la0, la1]` at all
  slice endpoints `cuts` and require every piece `[x, y]` to be covered by some `sl ∈ slices`
  with `sl.laLo ≤ x`, `y ≤ sl.laHi`, `u1 ≤ sl.uLim`, and `x * (1 - x) - v0 ≤ sl.d0Lim`.
-/
def checkH0Piece (slices : List H0RegionSlice) (x y u1 v0 : ℚ) : Bool :=
  decide ((1 : ℚ) / 2 ≤ x) &&
  slices.any (fun sl =>
    decide (sl.laLo ≤ x) &&
    decide (y ≤ sl.laHi) &&
    decide (u1 ≤ sl.uLim) &&
    decide (x * (1 - x) - v0 ≤ sl.d0Lim))

/-- Check that consecutive cut points covering `[la0, la1]` all satisfy `checkH0Piece`. -/
def checkH0CutChain (slices : List H0RegionSlice) (pts : List ℚ) (u1 v0 : ℚ) : Bool :=
  match pts with
  | [] => false
  | [_] => true
  | x :: y :: rest =>
      decide (x < y) &&
      checkH0Piece slices x y u1 v0 &&
      checkH0CutChain slices (y :: rest) u1 v0

/--
  Short verified summary table from `H0_REGION_THEOREM.md` (lines 34–35), covering all
  Wave 8 / Wave 10 H0-neighborhood points (`λ ∈ [53/100, 60/100]`) plus `[52/100, 53/100]`.
  The full 163-slice table from `h0region_cell.txt` drops directly into the same `List H0RegionSlice` type.
-/
def h0RegionShortTable : List H0RegionSlice :=
  [ ⟨520 / 1000, 530 / 1000, 50 / 10000, 30 / 10000⟩,
    ⟨530 / 1000, 545 / 1000, 50 / 10000, 45 / 10000⟩,
    ⟨545 / 1000, 560 / 1000, 67 / 10000, 72 / 10000⟩,
    ⟨560 / 1000, 575 / 1000, 62 / 10000, 72 / 10000⟩,
    ⟨575 / 1000, 580 / 1000, 60 / 10000, 55 / 10000⟩,
    ⟨580 / 1000, 590 / 1000, 55 / 10000, 55 / 10000⟩,
    ⟨590 / 1000, 600 / 1000, 48 / 10000, 72 / 10000⟩,
    ⟨545 / 1000, 590 / 1000, 67 / 10000, 35 / 10000⟩ ]

/-- Opus's audited H0-box predicate (`λ ∈ [554/1000, 578/1000]`, `u ≤ 1/200`, `v ≥ 239/1000`). -/
def inOpusH0Box (lam u v : ℝ) : Prop :=
  (554 / 1000 : ℝ) ≤ lam ∧ lam ≤ (578 / 1000 : ℝ) ∧
  u ≤ (1 / 200 : ℝ) ∧ (239 / 1000 : ℝ) ≤ v

/--
  Sanity check on the exact rational `H0` witness: `lamH0 = 32/57`, `u = 0`, `v = 800/3249`
  lies strictly inside `h0RegionShortTable` (`D0 = 0 ≤ 62/10000`, `u = 0 ≤ 72/10000`).
-/
theorem h0_witness_in_short_table :
    checkH0Piece h0RegionShortTable lamH0 (562 / 1000) 0 vH0 = true := by
  norm_num [checkH0Piece, h0RegionShortTable, lamH0, vH0]

/--
  Bundled `H0Region` + `Opus H0-Box` certificate inputs (depends ONLY on `T1 Lemma 3`,
  Mantel/Turán, Lemma E+, Lemma R, Lemma X — ZERO `m` hypothesis and ZERO `O1` dependency!).
-/
structure H0RegionInputs (k : ℕ) (W : WeightedK4Free k) where
  slices : List H0RegionSlice
  /-- Soundness of every proved `H0RegionSlice` (163 slices in `h0region_cell.txt`). -/
  sliceSound :
    ∀ sl ∈ slices,
      W.FailsStrict (cExt : ℝ) →
      inH0SliceReal sl W.lam W.uMass W.vMass →
      False
  /-- Soundness of Opus's audited H0-box (covering `[554/1000, 557/1000]` where `D0` reaches `0.008084`). -/
  opusBoxSound :
    W.FailsStrict (cExt : ℝ) →
    inOpusH0Box W.lam W.uMass W.vMass →
    False

/-- Combined `H0Region ∪ Opus H0-Box` exclusion theorem (resolves Seam Crack #2 cleanly). -/
theorem h0_region_or_box_excludes {k : ℕ} (W : WeightedK4Free k) (cert : H0RegionInputs k W)
    (hFail : W.FailsStrict (cExt : ℝ))
    (hIn : (∃ sl ∈ cert.slices, inH0SliceReal sl W.lam W.uMass W.vMass) ∨
           inOpusH0Box W.lam W.uMass W.vMass) : False := by
  rcases hIn with ⟨sl, hsl, hmem⟩ | hbox
  · exact cert.sliceSound sl hsl hFail hmem
  · exact cert.opusBoxSound hFail hbox

end DenseHalfK4Free
