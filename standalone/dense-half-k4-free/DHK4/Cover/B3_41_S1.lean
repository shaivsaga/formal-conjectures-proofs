module

public import DHK4.Cover.B3_41_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_41_S1

def t1 : Tree Lf := .lf (.sg ⟨(.b (78481/1000000)), .triv, (-35000), false, 180000, 322750, 3133300, 35000, 746329, 390019, 431796, 41797, 30783515000, 41247, 50000, 55000,
 ⟨64575739920, 21248751645, 126118634500, [.fl (-35000) 0, .fl 0 195009, .fl 195009 390019]⟩,
 ⟨35742739920, 21248751645, 106255631250, [.fl (-35000) 0, .fl 0 195009, .fl 195009 390019]⟩,
 ⟨62075739920, 23748751645, 127840828500, [.fl (-35000) 0, .fl 0 390019]⟩,
 ⟨33242739920, 23748751645, 107977825250, [.fl (-35000) 0, .fl 0 390019]⟩⟩)
theorem t1_ok : run lfOK t1 B3_41_R.cL2 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_41_R.cL2 = true := t1_ok

end DHK4.Cover.Cov.B3_41_S1
