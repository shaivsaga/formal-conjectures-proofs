module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

/-! COVER tile, low mass [580000, 586000], excess density [110000, 129901], in units 10⁻⁶. Written by `emit.py`. -/

namespace DHK4.Cover.Cov.B5_00

def r0 : Root := ⟨580000, 586000, 110000, 129901, 6014, 11000, (-34728), 4391, 417441⟩
def k0 : Cell := r0.cell
def t1 : Tree Lf := .lf (.sg ⟨(.a (99763/500000)), .d, (-47501), false, 0, 527929, 9667200, 86000, 417441, 220474, 475383, 117710, 40290926000, 96519, 110000, 129901,
 ⟨45132739920, 51802195099, 194997439227, [.fl (-86000) 0, .fl 0 220474]⟩,
 ⟨6013739920, 51802195099, 145826132167, [.fl (-86000) 0, .fl 0 220474]⟩,
 ⟨35182239920, 61752695099, 207505133095, [.fl (-86000) 0, .fl 0 220474]⟩,
 ⟨(-3936760080), 61752695099, 158333298106, [.fl (-86000) 0, .fl 0 220474]⟩⟩)
theorem t1_ok : run lfOK t1 k0 = true := by decide +kernel

theorem root_ok : r0.ok = true := by decide +kernel

theorem rect : DHK4.Rect (1 / 2 + (110000 : ℕ) / 1000000) (1 / 2 + (129901 : ℕ) / 1000000) ((580000 : ℕ) / 1000000) ((586000 : ℕ) / 1000000) :=
  tile_sound r0 t1 root_ok t1_ok

end DHK4.Cover.Cov.B5_00
