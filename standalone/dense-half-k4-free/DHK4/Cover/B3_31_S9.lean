module

public import DHK4.Cover.B3_31_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_31_S9

def t1 : Tree Lf := .lf (.sg ⟨(.a (66473/1000000)), .u, 14616, false, 128088, 312833, 4787200, 31500, 779226, 403777, 427451, 39196, 57649619000, 73984, 50000, 52500,
 ⟨35607739920, 21191161437, 93948656039, [.fl (-31500) 0, .fl 0 403777]⟩,
 ⟨7300739920, 21191161437, 75117360771, [.fl (-31500) 0, .fl 0 403777]⟩,
 ⟨34357739920, 22441161437, 94780166153, [.fl (-31500) 0, .fl 0 403777]⟩,
 ⟨6050739920, 22441161437, 75948870885, [.fl (-31500) 0, .fl 0 403777]⟩⟩)
theorem t1_ok : run lfOK t1 B3_31_R.cR3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_31_R.cR3 = true := t1_ok

end DHK4.Cover.Cov.B3_31_S9
