module

public import DHK4.Cover.B3_31_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_31_S2

def t1 : Tree Lf := .lf (.sg ⟨(.a (71453/1000000)), .q, 8208, false, 136792, 311948, 4573600, 31500, 584419, 398797, 427451, 39196, 37359198500, 63926, 50000, 52500,
 ⟨35607739920, 21191161437, 92929917540, [.fl (-31500) 0, .fl 0 398797]⟩,
 ⟨21454739920, 21191161437, 83541218584, [.fl (-31500) 0, .fl 0 398797]⟩,
 ⟨34357739920, 22441161437, 93759075324, [.fl (-31500) 0, .fl 0 398797]⟩,
 ⟨20204739920, 22441161437, 84370376368, [.fl (-31500) 0, .fl 0 398797]⟩⟩)
theorem t1_ok : run lfOK t1 B3_31_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_31_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B3_31_S2
