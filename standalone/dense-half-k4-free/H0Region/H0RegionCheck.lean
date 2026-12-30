module

public import H0Region.Region
public import DenseHalfK4Free.H0Region

/-! # The H0-region checker: slabs, coverage, and the whole-box `R`-leaf rule -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

variable {k : ℕ} {W : WeightedK4Free k}

/-- A head whose part of the region contains no strictly failing graph. -/
def Excl (H : Head) : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) → (H.1 : ℝ) / 1048576 ≤ W.lam →
    W.lam ≤ (H.2.1 : ℝ) / 1048576 → W.lam * (1 - W.lam) - W.vMass ≤ (H.2.2.1 : ℝ) / 1048576 →
    W.uMass ≤ (H.2.2.2 : ℝ) / 1048576 → False

theorem Piece.excl (P : Piece) (h0 : P.side = true) (h1 : P.ok1 = true) (h2 : P.ok2 = true) : Excl P.head :=
  fun _ hF a b c d => piece_sound P h0 h1 h2 hF a b c d

theorem dle_real {a b : ℕ} (h : dle a b = true) : (a : ℝ) / 100000 ≤ (b : ℝ) / 1048576 := by
  have : a * 1048576 ≤ b * 100000 := Nat.le_of_ble_eq_true h
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; exact_mod_cast this

theorem covers_sound (s : Slab) (hF : W.FailsStrict (cExt : ℝ)) (h1 : W.lam ≤ (s.2.1 : ℝ) / 100000)
    (hd : W.lam * (1 - W.lam) - W.vMass ≤ (s.2.2.1 : ℝ) / 100000) (hu : W.uMass ≤ (s.2.2.2 : ℝ) / 100000) :
    ∀ (L : List Head) (x : ℕ), (∀ H ∈ L, Excl H) → covers s L x = true → (x : ℝ) / 1048576 ≤ W.lam → False := by
  intro L
  induction L with
  | nil => intro x _ h; exact absurd h (by simp [covers])
  | cons H L ih =>
    obtain ⟨A0, A1, dl, u⟩ := H
    intro x hL h hx
    have hH : Excl (A0, A1, dl, u) := hL _ (by simp)
    have hL' : ∀ H ∈ L, Excl H := fun H h => hL H (List.mem_cons_of_mem _ h)
    unfold covers at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, _⟩ := hc
      have e3 : (A0 : ℝ) / 1048576 ≤ (x : ℝ) / 1048576 := by
        have : (A0 : ℝ) ≤ x := by exact_mod_cast Nat.le_of_ble_eq_true c3
        gcongr
      rcases le_total W.lam ((A1 : ℝ) / 1048576) with hl | hl
      · exact hH W hF (e3.trans hx) hl (hd.trans (dle_real c1)) (hu.trans (dle_real c2))
      · rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact hH W hF (e3.trans hx) (h1.trans (dle_real h)) (hd.trans (dle_real c1)) (hu.trans (dle_real c2))
        · exact ih A1 hL' h hl
    · exact ih x hL' h hx

/-- **Slab theorem.** If the proved heads cover a slab `(la0, la1, delta, u0)`, no graph in the slab fails strictly. -/
theorem checkH0Slab_sound {H : List Head} (hH : ∀ h ∈ H, Excl h) (s : Slab) (hs : slabOK H s = true)
    (hF : W.FailsStrict (cExt : ℝ)) (h0 : (s.1 : ℝ) / 100000 ≤ W.lam) (h1 : W.lam ≤ (s.2.1 : ℝ) / 100000)
    (hd : W.lam * (1 - W.lam) - W.vMass ≤ (s.2.2.1 : ℝ) / 100000) (hu : W.uMass ≤ (s.2.2.2 : ℝ) / 100000) : False := by
  refine covers_sound s hF h1 hd hu H _ hH hs (le_trans ?_ h0)
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  exact_mod_cast Nat.div_mul_le_self _ _

/-- The slice of Lane B's `H0RegionSlice` type that belongs to a slab. -/
def Slab.slice (s : Slab) : H0RegionSlice := ⟨s.1 / 100000, s.2.1 / 100000, s.2.2.1 / 100000, s.2.2.2 / 100000⟩

/-- `u` is nonnegative and `u, v` are the masses of the graph: one piece `[x, y]` of the whole-box rule. -/
theorem checkH0Piece_sound {sl : List H0RegionSlice}
    (hsl : ∀ s ∈ sl, ∀ {k : ℕ} (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) → inH0SliceReal s W.lam W.uMass W.vMass → False)
    {x y u1 v0 : ℚ} (h : checkH0Piece sl x y u1 v0 = true) (hF : W.FailsStrict (cExt : ℝ)) (hx : (x : ℝ) ≤ W.lam)
    (hy : W.lam ≤ (y : ℝ)) (hu : W.uMass ≤ (u1 : ℝ)) (hv : (v0 : ℝ) ≤ W.vMass) : False := by
  simp only [checkH0Piece, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hx2, s, hs, ⟨⟨c1, c2⟩, c3⟩, c4⟩ := h
  refine hsl s hs W hF ⟨le_trans (by exact_mod_cast c1) hx, hy.trans (by exact_mod_cast c2), ?_,
    hu.trans (by exact_mod_cast c3)⟩
  have h1 : (1 / 2 : ℝ) ≤ (x : ℝ) := by
    have : ((1 / 2 : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
    push_cast at this; exact this
  have h2 := lam_one_sub_lam_antitone h1 hx
  have h3 : (x : ℝ) * (1 - (x : ℝ)) - (v0 : ℝ) ≤ (s.d0Lim : ℝ) := by exact_mod_cast c4
  linarith

/-- **Whole-box `R`-leaf rule** of `h0region.h` (`coversRaw`): if consecutive cut points from `la0` to `la1` all pass, the box
`la ∈ [la0, la1], u ≤ u1, v ≥ v0` contains no strictly failing graph, for every density `m`. -/
theorem checkH0CutChain_sound {sl : List H0RegionSlice}
    (hsl : ∀ s ∈ sl, ∀ {k : ℕ} (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) → inH0SliceReal s W.lam W.uMass W.vMass → False)
    {u1 v0 : ℚ} (hF : W.FailsStrict (cExt : ℝ)) (hu : W.uMass ≤ (u1 : ℝ)) (hv : (v0 : ℝ) ≤ W.vMass) :
    ∀ (x y : ℚ) (pts : List ℚ), checkH0CutChain sl (x :: y :: pts) u1 v0 = true → (x : ℝ) ≤ W.lam →
      W.lam ≤ (((y :: pts).getLast (by simp) : ℚ) : ℝ) → False := by
  intro x y pts
  induction pts generalizing x y with
  | nil =>
    intro h hx hy
    simp only [checkH0CutChain, Bool.and_eq_true] at h
    exact checkH0Piece_sound hsl h.1.2 hF hx (by simpa using hy) hu hv
  | cons z pts ih =>
    intro h hx hy
    rw [checkH0CutChain] at h
    simp only [Bool.and_eq_true] at h
    rcases le_total W.lam (y : ℝ) with hl | hl
    · exact checkH0Piece_sound hsl h.1.2 hF hx hl hu hv
    · exact ih y z h.2 hl (by simpa using hy)

end DenseHalfK4Free.H0R.Cell
