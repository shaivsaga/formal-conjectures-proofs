module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

/-! COVER tile, low mass [560000, 562000], excess density [110000, 129901], in units 10⁻⁶. Written by `emit.py`. -/

namespace DHK4.Cover.Cov.B5_04

def r0 : Root := ⟨560000, 562000, 110000, 129901, 5763, 11000, (-29544), 4642, 485477⟩
def k0 : Cell := r0.cell
def t1 : Tree Lf := .sp 3 (mil 242738) (.lf (.sc (.sum (.a (49877/250000)) .d (83849/1000000))))
 (.lf (.sg ⟨(.a (49877/250000)), .triv, (-62000), false, 207000, 329500, 2233300, 62000, 485477, 240492, 475383, 117710, 34741574000, 71562, 110000, 129901,
 ⟨39948739920, 51802195099, 159307081000, [.fl (-62000) 0, .fl 0 240492]⟩,
 ⟨5762739920, 51802195099, 133706578500, [.fl (-62000) 0, .fl 0 240492]⟩,
 ⟨29998239920, 61752695099, 166758723500, [.fl (-62000) 0, .fl 0 240492]⟩,
 ⟨(-4187760080), 61752695099, 141157891500, [.fl (-62000) 0, .fl 0 240492]⟩⟩))
theorem t1_ok : run lfOK t1 k0 = true := by decide +kernel

theorem root_ok : r0.ok = true := by decide +kernel

theorem rect : DHK4.Rect (1 / 2 + (110000 : ℕ) / 1000000) (1 / 2 + (129901 : ℕ) / 1000000) ((560000 : ℕ) / 1000000) ((562000 : ℕ) / 1000000) :=
  tile_sound r0 t1 root_ok t1_ok

end DHK4.Cover.Cov.B5_04
