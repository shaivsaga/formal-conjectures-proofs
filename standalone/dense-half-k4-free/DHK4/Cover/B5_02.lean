module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

/-! COVER tile, low mass [592000, 594000], excess density [110000, 129901], in units 10⁻⁶. Written by `emit.py`. -/

namespace DHK4.Cover.Cov.B5_02

def r0 : Root := ⟨592000, 594000, 110000, 129901, 6177, 11000, (-36541), 4228, 392210⟩
def k0 : Cell := r0.cell
def t1 : Tree Lf := .lf (.sg ⟨(.a (199827/1000000)), .d, (-5305), false, 0, 1000000, 25438200, 94000, 392210, 208173, 475383, 117710, 41095740000, 104780, 110000, 129901,
 ⟨46945739920, 51802195099, 384670000000, [.fl (-94000) 0, .fl 0 208173]⟩,
 ⟨6176739920, 51802195099, 284746000000, [.fl (-94000) 0, .fl 0 208173]⟩,
 ⟨36995239920, 61752695099, 409059000000, [.fl (-94000) 0, .fl 0 208173]⟩,
 ⟨(-3773760080), 61752695099, 309135000000, [.fl (-94000) 0, .fl 0 208173]⟩⟩)
theorem t1_ok : run lfOK t1 k0 = true := by decide +kernel

theorem root_ok : r0.ok = true := by decide +kernel

theorem rect : DHK4.Rect (1 / 2 + (110000 : ℕ) / 1000000) (1 / 2 + (129901 : ℕ) / 1000000) ((592000 : ℕ) / 1000000) ((594000 : ℕ) / 1000000) :=
  tile_sound r0 t1 root_ok t1_ok

end DHK4.Cover.Cov.B5_02
