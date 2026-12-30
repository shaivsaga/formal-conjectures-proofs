module

public import H0Region.PieceDefs

/-! H0 certificates are written directly with `Piece` and `Tree` constructors. -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

theorem and_ok {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

end DenseHalfK4Free.H0R.Cell
