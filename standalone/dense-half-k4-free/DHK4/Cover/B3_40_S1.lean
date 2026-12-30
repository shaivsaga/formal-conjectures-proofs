module

public import DHK4.Cover.B3_40_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_40_S1

def t1 : Tree Lf := .lf (.sg ⟨(.b (99487/1000000)), .triv, (-31500), false, 176500, 321875, 3250000, 31500, 612230, 372513, 439070, 46966, 23084245000, 37706, 55000, 60000,
 ⟨61414739920, 23844181887, 126379108375, [.fl (-31500) 0, .fl 0 372513]⟩,
 ⟨34105739920, 23844181887, 107756064625, [.fl (-31500) 0, .fl 0 372513]⟩,
 ⟨58914739920, 26344181887, 128084080250, [.fl (-31500) 0, .fl 0 372513]⟩,
 ⟨31605739920, 26344181887, 109460714625, [.fl (-31500) 0, .fl 0 372513]⟩⟩)
theorem t1_ok : run lfOK t1 B3_40_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_40_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B3_40_S1
