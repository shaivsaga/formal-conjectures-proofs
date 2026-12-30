module

public import DHK4.Cover.CovLeaf
public import DHK4.Cover.SmallDeficit
public import DHK4.Profile.CheckSound
public import H0Region.H0RegionMain

/-! # The COVER tree: splits, the root window, and the stability core -/

@[expose] public section

namespace DHK4.Cover.Cov
open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts DHK4.Shoulder

/-- A certificate tree over any leaf type. Axis 0 is `h`, 1 is `ε`, 2 is `Q`, otherwise `W`. -/
inductive Tree (L : Type) where
  | sp (ax : Nat) (m : ℚ) (a b : Tree L)
  | lf (x : L)

def left (c : Cell) (m : ℚ) : Nat → Cell
  | 0 => { c with h := m }
  | 1 => { c with E := m }
  | 2 => { c with V := m }
  | _ => { c with W := m }
def right (c : Cell) (m : ℚ) : Nat → Cell
  | 0 => { c with l := m }
  | 1 => { c with e := m }
  | 2 => { c with v := m }
  | _ => { c with w := m }

def run {L : Type} (ok : Cell → L → Bool) : Tree L → Cell → Bool
  | .sp ax m a b, c => run ok a (left c m ax) && run ok b (right c m ax)
  | .lf x, c => c.ok && ok c x

/-- A leaf checker is sound if an accepted leaf excludes every failing graph in its cell. -/
def Sound {L : Type} (ok : Cell → L → Bool) : Prop :=
  ∀ {k : ℕ} (W : WeightedK4Free k) (c : Cell) (x : L), W.FailsStrict (cExt : ℝ) → c.ok = true → In W c →
    ok c x = true → False

theorem run_sound {L : Type} {ok : Cell → L → Bool} (H : Sound ok) (t : Tree L) :
    ∀ {k : ℕ} (W : WeightedK4Free k) (c : Cell), W.FailsStrict (cExt : ℝ) → In W c → run ok t c = true → False := by
  induction t with
  | lf x =>
    intro k W c hF I h
    simp only [run, Bool.and_eq_true] at h
    exact H W c x hF h.1 I h.2
  | sp ax m a b iha ihb =>
    intro k W c hF I h
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    rcases ax with _ | _ | _ | n
    · rcases le_total W.lam (m : ℝ) with g | g
      · exact iha W (left c m 0) hF ⟨I.l, g, I.e, I.E, I.v, I.V, I.w, I.Wt, I.g⟩ ha
      · exact ihb W (right c m 0) hF ⟨g, I.h, I.e, I.E, I.v, I.V, I.w, I.Wt, I.g⟩ hb
    · rcases le_total (eps W) (m : ℝ) with g | g
      · exact iha W (left c m 1) hF ⟨I.l, I.h, I.e, g, I.v, I.V, I.w, I.Wt, I.g⟩ ha
      · exact ihb W (right c m 1) hF ⟨I.l, I.h, g, I.E, I.v, I.V, I.w, I.Wt, I.g⟩ hb
    · rcases le_total (QCoord W) (m : ℝ) with g | g
      · exact iha W (left c m 2) hF ⟨I.l, I.h, I.e, I.E, I.v, g, I.w, I.Wt, I.g⟩ ha
      · exact ihb W (right c m 2) hF ⟨I.l, I.h, I.e, I.E, g, I.V, I.w, I.Wt, I.g⟩ hb
    · rcases le_total (WCoord W) (m : ℝ) with g | g
      · exact iha W (left c m (n + 3)) hF ⟨I.l, I.h, I.e, I.E, I.v, I.V, I.w, g, I.g⟩ ha
      · exact ihb W (right c m (n + 3)) hF ⟨I.l, I.h, I.e, I.E, I.v, I.V, g, I.Wt, I.g⟩ hb

/-! ## The stability core -/

theorem region : RegionSpec H0R.Cell.slabs := by
  intro s hs k W h1 h2 h3 h4
  exact h0_region W s hs h1 h2 h3 h4

/-! ## The root window -/

/-- `10⁻⁶` units. `G ≥ g` is proved by the small deficit test with witness `p`. -/
structure Root where
  l : Nat
  u : Nat
  e : Nat
  E : Nat
  g : Nat
  p : Nat
  v : Int
  V : Int
  W : Int

def mil (x : Int) : ℚ := (x : ℚ) / 1000000

def Root.cell (r : Root) : Cell :=
  ⟨mil r.l, mil r.u, mil r.e, mil r.E, mil r.v, mil r.V, 0, mil r.W, mil r.g⟩

def Root.ok (r : Root) : Bool :=
  let c := r.cell
  DHK4.Profile.Ck.small (Int.ofNat r.l) (Int.ofNat r.e) (Int.ofNat r.E) (Int.ofNat r.g) (Int.ofNat r.p) &&
  decide (1 / 2 < c.l ∧ c.h < 1 ∧ 2 * FQ < c.e ∧ c.E < 2 * cExt ∧ c.cp - c.g ≤ c.V ∧
    c.v ≤ cExt - (c.l - 1 / 2) / 2 - (1 - c.l) ^ 2 / 3 ∧ c.v ≤ cExt - (c.h - 1 / 2) / 2 - (1 - c.h) ^ 2 / 3 ∧
    (1 - c.l) ^ 2 / 3 - cExt ≤ (c.W - 1 / 2) * (c.l - 1 / 2) ∧
    (1 - c.h) ^ 2 / 3 - cExt ≤ (c.W - 1 / 2) * (c.h - 1 / 2))

theorem mil_nat (n : ℕ) : ((mil (n : ℤ) : ℚ) : ℝ) = (n : ℝ) / 1000000 := by unfold mil; push_cast; ring

open DHK4.Profile.Ck in
theorem g_sound {k : ℕ} (W : WeightedK4Free k) {l e E g p : ℕ} (hF : W.FailsStrict (cExt : ℝ))
    (h : small (Int.ofNat l) (Int.ofNat e) (Int.ofNat E) (Int.ofNat g) (Int.ofNat p) = true)
    (h0 : (0 : ℝ) < (l : ℝ) / 1000000) (h1 : (l : ℝ) / 1000000 ≤ W.lam) (h2 : W.lam < 1)
    (h3 : 2 * FVal < (e : ℝ) / 1000000) (h4 : (e : ℝ) / 1000000 ≤ eps W) (h5 : eps W ≤ (E : ℝ) / 1000000) :
    (g : ℝ) / 1000000 ≤ GVal W := by
  have rl := nat_rel l; have re := nat_rel e; have rE := nat_rel E; have rg := nat_rel g; have rp := nat_rel p
  simp only [small, Bool.and_eq_true, ps_iff] at h
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
  have a1 : (0 : ℝ) < (Int.ofNat p : ℤ) := by exact_mod_cast a1
  have a2 : (0 : ℝ) < 1000000 - 2 * (Int.ofNat p : ℤ) := by exact_mod_cast a2
  have a3 : (0 : ℝ) < 1000000 - (Int.ofNat l : ℤ) - (Int.ofNat p : ℤ) := by exact_mod_cast a3
  have a4 : (0 : ℝ) < 13600 * 1000000 * ((1000000 + 2 * (Int.ofNat p : ℤ)) * (1000000 + 2 * (Int.ofNat p : ℤ)))
    - 12996 * (1000000 * ((1000000 - 2 * (Int.ofNat p : ℤ)) * (1000000 - 2 * (Int.ofNat p : ℤ)))
      + 8 * 1000000 * (Int.ofNat p : ℤ) * (1000000 - 2 * (Int.ofNat p : ℤ) + 4 * (Int.ofNat E : ℤ)
        + 4 * (Int.ofNat g : ℤ))
      + 16 * ((Int.ofNat p : ℤ) * (Int.ofNat p : ℤ)) * (1000000 + 2 * (Int.ofNat E : ℤ))) := by
    exact_mod_cast a4
  rw [rp] at a1 a2; rw [rl, rp] at a3; rw [rp, rE, rg] at a4
  refine (small_deficit W _ _ _ _ ((p : ℝ) / 1000000) hF h0 h1 h2 h3 h4 h5 (by positivity) (by linarith)
    (by linarith) (by linarith) (by rw [c_eq]; linarith) ?_).le
  rintro G ε (rfl | rfl) b1 b2
  · exact smallQ_spec rl re rE rp (by push_cast; ring) (by linarith) (by linarith) a5 b1 b2
  · exact smallQ_spec rl re rE rp rg (by linarith) (by linarith) a6 b1 b2

theorem root_in {k : ℕ} (W : WeightedK4Free k) {r : Root} (hF : W.FailsStrict (cExt : ℝ)) (h : r.ok = true)
    (h1 : (r.l : ℝ) / 1000000 ≤ W.lam) (h2 : W.lam ≤ (r.u : ℝ) / 1000000)
    (h3 : (r.e : ℝ) / 1000000 ≤ eps W) (h4 : eps W ≤ (r.E : ℝ) / 1000000) : In W r.cell := by
  simp only [Root.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs, a1, a2, a3, a9, a4, a5, a6, a7, a8⟩ := h
  have a9 := lt_real a9
  have el : ((r.cell.l : ℚ) : ℝ) = (r.l : ℝ) / 1000000 := mil_nat _
  have eh : ((r.cell.h : ℚ) : ℝ) = (r.u : ℝ) / 1000000 := mil_nat _
  have ee' : ((r.cell.e : ℚ) : ℝ) = (r.e : ℝ) / 1000000 := mil_nat _
  have eE : ((r.cell.E : ℚ) : ℝ) = (r.E : ℝ) / 1000000 := mil_nat _
  have eg : ((r.cell.g : ℚ) : ℝ) = (r.g : ℝ) / 1000000 := mil_nat _
  have a1 := lt_real a1; have a2 := lt_real a2; have a3 := lt_real a3; have a4 := le_real a4
  have a5 := le_real a5; have a6 := le_real a6; have a7 := le_real a7; have a8 := le_real a8
  unfold Cell.cp at a4
  push_cast [FQ_cast] at a1 a2 a3 a4 a5 a6 a7 a8 a9
  rw [← el] at h1; rw [← eh] at h2; rw [← ee'] at h3; rw [← eE] at h4
  have hl : 1 / 2 < W.lam := by linarith
  have hl1 : W.lam < 1 := by linarith
  have hG : ((r.cell.g : ℚ) : ℝ) ≤ GVal W := by
    rw [eg]
    exact g_sound W hF hs (by rw [← el]; linarith) (by rw [← el]; exact h1) hl1 (by rw [← ee']; exact a3)
      (by rw [← ee']; exact h3) (by rw [← eE]; exact h4)
  have ha : 0 < aVal W := sub_pos.mpr hl
  have hw := w_identity W hl
  have hu := (coord W hl).1
  have hcl := clique_bound W (hi_nn W)
  rw [hi_edges, hi_sum] at hcl
  have ht : tVal W = 1 - W.lam := rfl
  have hav : aVal W = W.lam - 1 / 2 := rfl
  rw [ht] at hcl
  set l := ((r.cell.l : ℚ) : ℝ)
  set u := ((r.cell.h : ℚ) : ℝ)
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, hG⟩
  · -- `Q ≥ c - a/2 - t²/3`, concave in `h`
    have hGt := DHK4.Profile.GVal_upper W
    rw [ht, hav] at hGt
    have h5 : (r.cell.v : ℝ) ≤ (cExt : ℝ) - (W.lam - 1 / 2) / 2 - (1 - W.lam) ^ 2 / 3 := by
      rcases (h1.trans h2).eq_or_lt with h6 | h6
      · have : W.lam = l := by linarith
        rw [this]; exact a5
      · refine le_of_mul_le_mul_left ?_ (sub_pos.mpr h6)
        linarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr a5),
          mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr a6),
          mul_nonneg (sub_pos.mpr h6).le (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]
    unfold QCoord CVal; linarith
  · unfold QCoord CVal; linarith
  · -- `W ≥ 0`
    have hz := z_nonneg W hF hl
    have hC : 0 < CVal W := by unfold CVal; linarith
    change ((0 : ℚ) : ℝ) ≤ _
    rw [Rat.cast_zero]
    have h6 := DHK4.Profile.uMass_nn W
    have h7 : 0 ≤ (1 + 2 * aVal W) * WCoord W := by
      have := mul_nonneg (by linarith : 0 ≤ 4 * W.lam) hC.le
      linarith
    exact nonneg_of_mul_nonneg_right h7 (by linarith)
  · -- `W ≤ 1/2 + (t²/3 - c)/a`, convex in `h`
    have h5 : (1 - W.lam) ^ 2 / 3 - (cExt : ℝ) ≤ ((r.cell.W : ℝ) - 1 / 2) * (W.lam - 1 / 2) := by
      rcases (h1.trans h2).eq_or_lt with h6 | h6
      · have : W.lam = l := by linarith
        rw [this]; exact a7
      · refine le_of_mul_le_mul_left ?_ (sub_pos.mpr h6)
        linarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr a7),
          mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr a8),
          mul_nonneg (sub_pos.mpr h6).le (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]
    refine le_of_mul_le_mul_left ?_ ha
    rw [hav] at hw ⊢
    linarith

/-- An accepted certificate closes its window. -/
theorem cert_sound {L : Type} {ok : Cell → L → Bool} (H : Sound ok) (r : Root) (t : Tree L)
    (h1 : r.ok = true) (h2 : run ok t r.cell = true) :
    DHK4.Rect (1 / 2 + (r.e : ℚ) / 1000000) (1 / 2 + (r.E : ℚ) / 1000000) ((r.l : ℚ) / 1000000)
      ((r.u : ℚ) / 1000000) := by
  intro k W hF a b c d
  push_cast at a b c d
  exact run_sound H t W _ hF (root_in W hF h1 c d (by unfold eps; linarith) (by unfold eps; linarith)) h2

/-- The scalar leaves with the real stability core. -/
theorem scalar_sound : Sound (leafOK H0R.Cell.slabs) := fun W _ _ hF hc I h => leaf_sound (W := W) region hF hc I h

end DHK4.Cover.Cov
