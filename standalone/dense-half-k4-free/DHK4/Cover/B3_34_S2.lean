module

public import DHK4.Cover.B3_34_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_34_S2

def t1 : Tree Lf := .lf (.sg ⟨(.a (75187/1000000)), .q, 7454, false, 137546, 312137, 4548400, 29750, 597897, 395938, 431796, 41797, 36063435750, 60318, 52500, 55000,
 ⟨34697739920, 22498751645, 94251927266, [.fl (-29750) 0, .fl 0 395938]⟩,
 ⟨20878739920, 22498751645, 85096324782, [.fl (-29750) 0, .fl 0 395938]⟩,
 ⟨33447739920, 23748751645, 95080026727, [.fl (-29750) 0, .fl 0 395938]⟩,
 ⟨19628739920, 23748751645, 85924424243, [.fl (-29750) 0, .fl 0 395938]⟩⟩)
theorem t1_ok : run lfOK t1 B3_34_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_34_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B3_34_S2
