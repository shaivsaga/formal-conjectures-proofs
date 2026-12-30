module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

/-! COVER tile, low mass [562000, 568000], excess density [110000, 129901], in units 10⁻⁶. Written by `emit.py`. -/

namespace DHK4.Cover.Cov.B5_05

def r0 : Root := ⟨562000, 568000, 110000, 129901, 5788, 11000, (-30804), 4617, 476505⟩
def k0 : Cell := r0.cell
def t1 : Tree Lf := .sp 3 (mil 238252) (.lf (.sc (.sum (.a (199367/1000000)) .d (93929/1000000))))
 (.lf (.sg ⟨(.a (199367/1000000)), .triv, (-68000), false, 213000, 331000, 2033300, 68000, 476505, 238633, 475383, 117710, 37019340000, 77690, 110000, 129901,
 ⟨41208739920, 51802195099, 162098412000, [.fl (-68000) 0, .fl 0 238633]⟩,
 ⟨5787739920, 51802195099, 135330442000, [.fl (-68000) 0, .fl 0 238633]⟩,
 ⟨31258239920, 61752695099, 169618070000, [.fl (-68000) 0, .fl 0 238633]⟩,
 ⟨(-4162760080), 61752695099, 142850100000, [.fl (-68000) 0, .fl 0 238633]⟩⟩))
theorem t1_ok : run lfOK t1 k0 = true := by decide +kernel

theorem root_ok : r0.ok = true := by decide +kernel

theorem rect : DHK4.Rect (1 / 2 + (110000 : ℕ) / 1000000) (1 / 2 + (129901 : ℕ) / 1000000) ((562000 : ℕ) / 1000000) ((568000 : ℕ) / 1000000) :=
  tile_sound r0 t1 root_ok t1_ok

end DHK4.Cover.Cov.B5_05
