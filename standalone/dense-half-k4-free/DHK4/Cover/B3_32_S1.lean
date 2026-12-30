module

public import DHK4.Cover.B3_32_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_32_S1

def t1 : Tree Lf := .lf (.sg ⟨(.b (39067/500000)), .triv, (-31500), false, 176500, 321875, 3250000, 31500, 762299, 391241, 397881, 27259, 30916418500, 40557, 40000, 41250,
 ⟨68914739920, 15787577654, 121139612250, [.fl (-31500) 0, .fl 0 391241]⟩,
 ⟨38500739920, 15787577654, 100283077875, [.fl (-31500) 0, .fl 0 391241]⟩,
 ⟨68289739920, 16412577654, 121568027875, [.fl (-31500) 0, .fl 0 391241]⟩,
 ⟨37875739920, 16412577654, 100711493500, [.fl (-31500) 0, .fl 0 391241]⟩⟩)
theorem t1_ok : run lfOK t1 B3_32_R.cL2 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_32_R.cL2 = true := t1_ok

end DHK4.Cover.Cov.B3_32_S1
