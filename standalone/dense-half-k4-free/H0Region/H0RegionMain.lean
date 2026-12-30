module

public import H0Region.H0RegionTable

/-! # The H0-region theorem on real weighted K4-free graphs, with no hypotheses left -/

@[expose] public section

namespace DenseHalfK4Free

open H0R.Cell

/-- **H0-region theorem.** For each of the 163 slabs `(la0, la1, delta, u0)` of `h0region_cell.txt`: no weighted K4-free graph with
`λ ∈ [la0, la1]`, `λ (1 - λ) - v ≤ delta` and `u ≤ u0` fails strictly at `425 / 6498`. No condition on the density. -/
theorem h0_region {k : ℕ} (W : WeightedK4Free k) (s : Slab) (hs : s ∈ slabs) (h0 : (s.1 : ℝ) / 100000 ≤ W.lam)
    (h1 : W.lam ≤ (s.2.1 : ℝ) / 100000) (hd : missingHubRingMass W ≤ (s.2.2.1 : ℝ) / 100000)
    (hu : W.uMass ≤ (s.2.2.2 : ℝ) / 100000) : ¬ W.FailsStrict (cExt : ℝ) := fun hF =>
  checkH0Slab_sound heads_ok s (List.all_eq_true.mp slabs_ok s hs) hF h0 h1 hd hu

/-- The table as Lane B's slices. -/
def h0Slices : List H0RegionSlice := slabs.map Slab.slice

theorem h0Slices_sound : ∀ sl ∈ h0Slices, ∀ {k : ℕ} (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) →
    inH0SliceReal sl W.lam W.uMass W.vMass → False := by
  intro sl hsl k W hF h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsl
  obtain ⟨a, b, c, d⟩ := h
  simp only [Slab.slice] at a b c d
  push_cast at a b c d
  exact h0_region W s hs a b c d hF

/-- The heads cover `[x, e / 1000]` for `v ≥ vn / 1000`, `u ≤ un / 1000`; `x` has unit `2^-20`. -/
def coversV (e vn un : Nat) : List Head → Nat → Bool
  | [], _ => false
  | (A0, A1, dl, u) :: L, x =>
    if Nat.ble A0 x && Nat.ble x A1 && Nat.ble (un * 1048576) (u * 1000) &&
        Nat.ble (x * (1048576 - x) * 1000) (dl * 1048576 * 1000 + vn * 1048576 * 1048576) then
      Nat.ble (e * 1048576) (A1 * 1000) || coversV e vn un L A1 else coversV e vn un L x

theorem coversV_sound {k : ℕ} {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) {e vn un : ℕ}
    (h1 : W.lam ≤ (e : ℝ) / 1000) (hv : (vn : ℝ) / 1000 ≤ W.vMass) (hu : W.uMass ≤ (un : ℝ) / 1000) (hla : W.lam ≤ 1) :
    ∀ (L : List Head) (x : ℕ), 524288 ≤ x → (∀ H ∈ L, Excl H) → coversV e vn un L x = true →
      (x : ℝ) / 1048576 ≤ W.lam → False := by
  intro L
  induction L with
  | nil => intro x _ _ h; exact absurd h (by simp [coversV])
  | cons H L ih =>
    obtain ⟨A0, A1, dl, u⟩ := H
    intro x hx2 hL h hx
    have hH : Excl (A0, A1, dl, u) := hL _ (by simp)
    have hL' : ∀ H ∈ L, Excl H := fun H h => hL H (List.mem_cons_of_mem _ h)
    unfold coversV at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
      have c1 : A0 ≤ x := Nat.le_of_ble_eq_true c1
      have c2 : x ≤ A1 := Nat.le_of_ble_eq_true c2
      have c3 : (un : ℝ) * 1048576 ≤ u * 1000 := by exact_mod_cast Nat.le_of_ble_eq_true c3
      have hx1 : x ≤ 1048576 := by
        have : (x : ℝ) ≤ 1048576 := by
          have := hx.trans hla; rw [div_le_one (by norm_num)] at this; exact this
        exact_mod_cast this
      have c4 : (x : ℝ) * (1048576 - x) * 1000 ≤ dl * 1048576 * 1000 + vn * 1048576 * 1048576 := by
        have h5 := Nat.le_of_ble_eq_true c4
        have h6 : (((x * (1048576 - x) * 1000 : ℕ)) : ℝ) ≤ ((dl * 1048576 * 1000 + vn * 1048576 * 1048576 : ℕ) : ℝ) := by
          exact_mod_cast h5
        push_cast [Nat.cast_sub hx1] at h6; exact h6
      have e3 : (A0 : ℝ) / 1048576 ≤ (x : ℝ) / 1048576 := by
        have : (A0 : ℝ) ≤ x := by exact_mod_cast c1
        gcongr
      have hxr : (1 / 2 : ℝ) ≤ (x : ℝ) / 1048576 := by
        have : (524288 : ℝ) ≤ x := by exact_mod_cast hx2
        rw [le_div_iff₀ (by norm_num)]; linarith
      have hd : W.lam * (1 - W.lam) - W.vMass ≤ (dl : ℝ) / 1048576 := by
        have := lam_one_sub_lam_antitone hxr hx; linarith
      have hu' : W.uMass ≤ (u : ℝ) / 1048576 := by linarith
      rcases le_total W.lam ((A1 : ℝ) / 1048576) with hl | hl
      · exact hH W hF (e3.trans hx) hl hd hu'
      · rw [Bool.or_eq_true] at h
        rcases h with h | h
        · have h7 : (e : ℝ) * 1048576 ≤ A1 * 1000 := by exact_mod_cast Nat.le_of_ble_eq_true h
          exact hH W hF (e3.trans hx) (by linarith) hd hu'
        · exact ih A1 (hx2.trans c2) hL' h hl
    · exact ih x hx2 hL' h hx

theorem opus_cover : coversV 578 239 5 heads 580911 = true := by decide +kernel

/-- **Lane B's structure `H0RegionInputs`, with every field proved**: the 163 slices and Opus's audited box. -/
def h0RegionInputs {k : ℕ} (W : WeightedK4Free k) : H0RegionInputs k W where
  slices := h0Slices
  sliceSound := fun sl hsl hF h => h0Slices_sound sl hsl W hF h
  opusBoxSound := fun hF ⟨a, b, c, d⟩ => by
    have hla : W.lam ≤ 1 := by linarith
    exact coversV_sound (e := 578) (vn := 239) (un := 5) hF (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) hla heads 580911 (by norm_num) heads_ok opus_cover (by push_cast; linarith)

/-- The whole-box rule of `h0region.h` with the 163-slice table: an accepted cut chain excludes the box for every density. -/
theorem R_leaf {k : ℕ} {W : WeightedK4Free k} {u1 v0 : ℚ} (x y : ℚ) (pts : List ℚ)
    (h : checkH0CutChain h0Slices (x :: y :: pts) u1 v0 = true) (hx : (x : ℝ) ≤ W.lam)
    (hy : W.lam ≤ (((y :: pts).getLast (by simp) : ℚ) : ℝ)) (hu : W.uMass ≤ (u1 : ℝ)) (hv : (v0 : ℝ) ≤ W.vMass) :
    ¬ W.FailsStrict (cExt : ℝ) := fun hF =>
  checkH0CutChain_sound (fun sl hsl _ W hF h => h0Slices_sound sl hsl W hF h) hF hu hv x y pts h hx hy

/-- The live `R` leaf of `opus_phase2/results/H570_554.tree`, with the exact doubles of the file:
`λ ∈ [0.554, 0.558]`, `u ≤ 0.003`, `v ≥ 0.240271`. -/
theorem live_R_leaf {k : ℕ} (W : WeightedK4Free k) (h0 : (((2494994193563255 / 4503599627370496 : ℚ)) : ℝ) ≤ W.lam)
    (h1 : W.lam ≤ ((2513008592072737 / 4503599627370496 : ℚ) : ℝ)) (hu : W.uMass ≤ ((3458764513820541 / 1152921504606846976 : ℚ) : ℝ))
    (hv : ((8656675088543491 / 36028797018963968 : ℚ) : ℝ) ≤ W.vMass) : ¬ W.FailsStrict (cExt : ℝ) :=
  R_leaf (2494994193563255 / 4503599627370496) (111 / 200) [139 / 250, 557 / 1000, 279 / 500, 2513008592072737 / 4503599627370496] (by decide +kernel) h0 h1 hu hv

end DenseHalfK4Free
