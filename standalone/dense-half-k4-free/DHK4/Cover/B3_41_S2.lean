module

public import DHK4.Cover.B3_41_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_41_S2

def t1 : Tree Lf := .lf (.sg ⟨(.a (35413/500000)), .q, 8328, false, 136672, 311918, 4577600, 35000, 559746, 397674, 431796, 41797, 38670110000, 69086, 50000, 55000,
 ⟨35742739920, 21248751645, 92914647586, [.fl (-35000) 0, .fl 0 198837, .fl 198837 397674]⟩,
 ⟨21325739920, 21248751645, 83315994972, [.fl (-35000) 0, .fl 0 397674]⟩,
 ⟨33242739920, 23748751645, 94579042034, [.fl (-35000) 0, .fl 0 397674]⟩,
 ⟨18825739920, 23748751645, 84980389420, [.fl (-35000) 0, .fl 0 397674]⟩⟩)
theorem t1_ok : run lfOK t1 B3_41_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_41_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B3_41_S2
