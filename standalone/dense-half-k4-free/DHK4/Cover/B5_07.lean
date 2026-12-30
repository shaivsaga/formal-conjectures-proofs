module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

/-! COVER tile, low mass [574000, 580000], excess density [110000, 129901], in units 10⁻⁶. Written by `emit.py`. -/

namespace DHK4.Cover.Cov.B5_07

def r0 : Root := ⟨574000, 580000, 110000, 129901, 5937, 11000, (-33396), 4468, 433612⟩
def k0 : Cell := r0.cell
def t1 : Tree Lf := .sp 3 (mil 216806) (.lf (.sc (.sum (.a (49867/250000)) .d (142589/1000000))))
 (.lf (.sg ⟨(.a (49867/250000)), .d, (-74217), false, 214939, 324318, 2056900, 80000, 433612, 226532, 475383, 117710, 39156960000, 90305, 110000, 129901,
 ⟨43800739920, 51802195099, 161942650515, [.fl (-80000) 0, .fl 0 226532]⟩,
 ⟨5936739920, 51802195099, 133116293721, [.fl (-80000) 0, .fl 0 226532]⟩,
 ⟨33850239920, 61752695099, 169518070359, [.fl (-80000) 0, .fl 0 226532]⟩,
 ⟨(-4013760080), 61752695099, 140691713565, [.fl (-80000) 0, .fl 0 226532]⟩⟩))
theorem t1_ok : run lfOK t1 k0 = true := by decide +kernel

theorem root_ok : r0.ok = true := by decide +kernel

theorem rect : DHK4.Rect (1 / 2 + (110000 : ℕ) / 1000000) (1 / 2 + (129901 : ℕ) / 1000000) ((574000 : ℕ) / 1000000) ((580000 : ℕ) / 1000000) :=
  tile_sound r0 t1 root_ok t1_ok

end DHK4.Cover.Cov.B5_07
