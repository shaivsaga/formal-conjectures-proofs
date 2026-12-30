module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

/-! COVER tile, low mass [568000, 574000], excess density [110000, 129901], in units 10⁻⁶. Written by `emit.py`. -/

namespace DHK4.Cover.Cov.B5_06

def r0 : Root := ⟨568000, 574000, 110000, 129901, 5861, 11000, (-32088), 4544, 452990⟩
def k0 : Cell := r0.cell
def t1 : Tree Lf := .sp 3 (mil 226495) (.lf (.sc (.sum (.a (49853/250000)) .d (60247/500000))))
 (.lf (.sg ⟨(.a (49853/250000)), .triv, (-74000), false, 219000, 332500, 1833300, 74000, 452990, 232588, 475383, 117710, 38065260000, 84032, 110000, 129901,
 ⟨42492739920, 51802195099, 164826264000, [.fl (-74000) 0, .fl 0 232588]⟩,
 ⟨5860739920, 51802195099, 136631594000, [.fl (-74000) 0, .fl 0 232588]⟩,
 ⟨32542239920, 61752695099, 172485069000, [.fl (-74000) 0, .fl 0 232588]⟩,
 ⟨(-4089760080), 61752695099, 144290066500, [.fl (-74000) 0, .fl 0 232588]⟩⟩))
theorem t1_ok : run lfOK t1 k0 = true := by decide +kernel

theorem root_ok : r0.ok = true := by decide +kernel

theorem rect : DHK4.Rect (1 / 2 + (110000 : ℕ) / 1000000) (1 / 2 + (129901 : ℕ) / 1000000) ((568000 : ℕ) / 1000000) ((574000 : ℕ) / 1000000) :=
  tile_sound r0 t1 root_ok t1_ok

end DHK4.Cover.Cov.B5_06
