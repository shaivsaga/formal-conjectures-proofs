module

public import DHK4.Cover.B3_40_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_40_S2

def t1 : Tree Lf := .lf (.sg ⟨(.a (78397/1000000)), .q, 7446, false, 136011, 314076, 4548200, 31500, 510191, 393603, 439070, 46966, 33524016500, 65709, 55000, 60000,
 ⟨34105739920, 23844181887, 95503914159, [.fl (-31500) 0, .fl 0 393603]⟩,
 ⟨20451739920, 23844181887, 86418323631, [.fl (-31500) 0, .fl 0 393603]⟩,
 ⟨31605739920, 26344181887, 97167260655, [.fl (-31500) 0, .fl 0 393603]⟩,
 ⟨17951739920, 26344181887, 88081670127, [.fl (-31500) 0, .fl 0 393603]⟩⟩)
theorem t1_ok : run lfOK t1 B3_40_R.cL5 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_40_R.cL5 = true := t1_ok

end DHK4.Cover.Cov.B3_40_S2
