module

public import DHK4.Cover.B3_43_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_43_S0

def t1 : Tree Lf := .lf (.sg ⟨(.b (112069/1000000)), .triv, (-30625), false, 177476, 304122, 3279100, 30625, 385323, 357744, 395482, 26578, 18789516875, 48764, 40000, 40625,
 ⟨68750739920, 15753943994, 109476828552, [.fl (-30625) 0, .fl 0 357744]⟩,
 ⟨38415739920, 15753943994, 89822031936, [.fl (-30625) 0, .fl 0 178872, .fl 178872 268308, .fl 268308 313026, .fl 313026 357744]⟩,
 ⟨68438239920, 16066443994, 109679373804, [.fl (-30625) 0, .fl 0 357744]⟩,
 ⟨38103239920, 16066443994, 90024273066, [.fl (-30625) 0, .fl 0 178872, .fl 178872 268308, .fl 268308 313026, .fl 313026 357744]⟩⟩)
theorem t1_ok : run lfOK t1 B3_43_R.cL2 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_43_R.cL2 = true := t1_ok

end DHK4.Cover.Cov.B3_43_S0
