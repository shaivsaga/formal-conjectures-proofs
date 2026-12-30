module

public import DHK4.Cover.CovSound

/-! # COVER tiles whose lower bound for `G` is raised by a PROFILE tree

At `lam` near `.52`, density near `.555`, no sign leaf exists just above the small deficit bound `g`. A short PROFILE
tree excludes `G ∈ [g, g₁]`, and the COVER tree starts from `G ≥ g₁`. -/

@[expose] public section

namespace DHK4.Cover.Cov
open DenseHalfK4Free DHK4.Cover DHK4.Profile

/-- The cell of `r` with `G ≥ g₁` and `Q ≤ V₁`. -/
def Root.up (r : Root) (g1 : Nat) (V1 : Int) : Cell := { r.cell with g := mil g1, V := mil V1 }

def upOK (r : Root) (g1 : Nat) (V1 : Int) (p : Ck.Tree) : Bool :=
  r.ok && Ck.run p (Int.ofNat r.l) (Int.ofNat r.u) (Int.ofNat r.e) (Int.ofNat r.E) (Int.ofNat r.g) (Int.ofNat g1) 0
    (1000000 - Int.ofNat r.l) && decide (r.cell.cp - mil g1 ≤ mil V1)

theorem hyb_sound (r : Root) (g1 : Nat) (V1 : Int) (p : Ck.Tree) (t : Tree Lf) (h1 : upOK r g1 V1 p = true)
    (h2 : run lfOK t (r.up g1 V1) = true) :
    DHK4.Rect (1 / 2 + (r.e : ℚ) / 1000000) (1 / 2 + (r.E : ℚ) / 1000000) ((r.l : ℚ) / 1000000)
      ((r.u : ℚ) / 1000000) := by
  intro k W hF a b c d
  push_cast at a b c d
  simp only [upOK, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨h0, hp⟩, hV⟩ := h1
  have a : (r.e : ℝ) / 1000000 ≤ eps W := by unfold eps; linarith
  have b : eps W ≤ (r.E : ℝ) / 1000000 := by unfold eps; linarith
  have I := root_in W hF h0 c d a b
  have eg : ((r.cell.g : ℚ) : ℝ) = (r.g : ℝ) / 1000000 := mil_nat _
  have hG : (g1 : ℝ) / 1000000 ≤ GVal W := by
    by_contra hn
    refine Ck.run_sound p (Ck.nat_rel r.l) (Ck.nat_rel r.u) (Ck.nat_rel r.e) (Ck.nat_rel r.E) (Ck.nat_rel r.g)
      (Ck.nat_rel g1) (p0' := 0) (p1' := 1 - (r.l : ℝ) / 1000000) (by push_cast; ring)
      (by rw [Int.cast_sub, Ck.nat_rel]; push_cast; ring) hp k W hF ?_
    exact { h_lo := c, h_hi := d, e_lo := a, e_hi := b, G_lo := eg ▸ I.g, G_hi := (not_le.mp hn).le
            p_lo := p_nonneg W, p_hi := by linarith [p_le_t W] }
  have hV := le_real hV
  unfold Cell.cp at hV
  push_cast [mil_nat] at hV
  refine run_sound lf_sound t W (r.up g1 V1) hF ⟨I.l, I.h, I.e, I.E, I.v, ?_, I.w, I.Wt, ?_⟩ h2
  · change QCoord W ≤ ((mil V1 : ℚ) : ℝ)
    unfold QCoord CVal; linarith [I.e]
  · change ((mil (g1 : ℤ) : ℚ) : ℝ) ≤ GVal W
    rw [mil_nat]; exact hG

end DHK4.Cover.Cov
