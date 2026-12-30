module

public import H0Region.PieceSyntax

/-! # Joining subtree lemmas with every coordinate explicit, so that no tree is unfolded while elaborating -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

variable {r : Row Dy} {h0 h1 j0 j1 d0 d1 b0 b1 g0 g1 : Dy} {m : Nat} {a b : Tree}

theorem join0 (ha : chk r a ⟨h0, q20 m, j0, j1, d0, d1, b0, b1, g0, g1⟩ = true) (hb : chk r b ⟨q20 m, h1, j0, j1, d0, d1, b0, b1, g0, g1⟩ = true) :
    chk r (.node 0 m a b) ⟨h0, h1, j0, j1, d0, d1, b0, b1, g0, g1⟩ = true := and_ok ha hb
theorem join1 (ha : chk r a ⟨h0, h1, j0, q20 m, d0, d1, b0, b1, g0, g1⟩ = true) (hb : chk r b ⟨h0, h1, q20 m, j1, d0, d1, b0, b1, g0, g1⟩ = true) :
    chk r (.node 1 m a b) ⟨h0, h1, j0, j1, d0, d1, b0, b1, g0, g1⟩ = true := and_ok ha hb
theorem join2 (ha : chk r a ⟨h0, h1, j0, j1, d0, q20 m, b0, b1, g0, g1⟩ = true) (hb : chk r b ⟨h0, h1, j0, j1, q20 m, d1, b0, b1, g0, g1⟩ = true) :
    chk r (.node 2 m a b) ⟨h0, h1, j0, j1, d0, d1, b0, b1, g0, g1⟩ = true := and_ok ha hb
theorem join3 (ha : chk r a ⟨h0, h1, j0, j1, d0, d1, b0, q20 m, g0, g1⟩ = true) (hb : chk r b ⟨h0, h1, j0, j1, d0, d1, q20 m, b1, g0, g1⟩ = true) :
    chk r (.node 3 m a b) ⟨h0, h1, j0, j1, d0, d1, b0, b1, g0, g1⟩ = true := and_ok ha hb
theorem join4 (ha : chk r a ⟨h0, h1, j0, j1, d0, d1, b0, b1, g0, q20 m⟩ = true) (hb : chk r b ⟨h0, h1, j0, j1, d0, d1, b0, b1, q20 m, g1⟩ = true) :
    chk r (.node 4 m a b) ⟨h0, h1, j0, j1, d0, d1, b0, b1, g0, g1⟩ = true := and_ok ha hb

/-- First regime from its literal row, tree and box. -/
theorem ok1_of {P : Piece} {r : Row Dy} {t : Tree} {c : Box Dy} (h : chk r t c = true) (hr : P.row P.q1 P.q1 = r) (ht : P.t1 = t)
    (hc : P.box 0 = c) : P.ok1 = true := by subst hr ht hc; exact h

end DenseHalfK4Free.H0R.Cell
