module

public import DHK4.Cover.B3_31_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_31_S3

def t1 : Tree Lf := .lf (.sg ⟨(.a (13723/200000)), .q, 38910, false, 108904, 297484, 7369000, 31500, 487016, 401635, 427451, 39196, 41368004000, 84942, 50000, 52500,
 ⟨21454739920, 21191161437, 73975348408, [.fl (-31500) 0, .fl 0 401635]⟩,
 ⟨14377739920, 21191161437, 69498511692, [.fl (-31500) 0, .fl 0 401635]⟩,
 ⟨20204739920, 22441161437, 74766060880, [.fl (-31500) 0, .fl 0 401635]⟩,
 ⟨13127739920, 22441161437, 70289224164, [.fl (-31500) 0, .fl 0 200817, .fl 200817 401635]⟩⟩)
theorem t1_ok : run lfOK t1 B3_31_R.cL6 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_31_R.cL6 = true := t1_ok

end DHK4.Cover.Cov.B3_31_S3
