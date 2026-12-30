module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

/-! COVER tile, low mass [586000, 592000], excess density [110000, 129901], in units 10⁻⁶. Written by `emit.py`. -/

namespace DHK4.Cover.Cov.B5_01

def r0 : Root := ⟨586000, 592000, 110000, 129901, 6094, 11000, (-36084), 4311, 403806⟩
def k0 : Cell := r0.cell
def t1 : Tree Lf := .lf (.sg ⟨(.a (39919/200000)), .d, (-24792), false, 0, 1000000, 24503500, 92000, 403806, 214405, 475383, 117710, 41461152000, 102676, 110000, 129901,
 ⟨46488739920, 51802195099, 377992000000, [.fl (-92000) 0, .fl 0 214405]⟩,
 ⟨6093739920, 51802195099, 280419000000, [.fl (-92000) 0, .fl 0 214405]⟩,
 ⟨36538239920, 61752695099, 402027000000, [.fl (-92000) 0, .fl 0 214405]⟩,
 ⟨(-3856760080), 61752695099, 304454000000, [.fl (-92000) 0, .fl 0 214405]⟩⟩)
theorem t1_ok : run lfOK t1 k0 = true := by decide +kernel

theorem root_ok : r0.ok = true := by decide +kernel

theorem rect : DHK4.Rect (1 / 2 + (110000 : ℕ) / 1000000) (1 / 2 + (129901 : ℕ) / 1000000) ((586000 : ℕ) / 1000000) ((592000 : ℕ) / 1000000) :=
  tile_sound r0 t1 root_ok t1_ok

end DHK4.Cover.Cov.B5_01
