module

public import DHK4.Cover.B3_31_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_31_S1

def t1 : Tree Lf := .lf (.sg ⟨(.b (41139/500000)), .triv, (-31500), false, 176500, 321875, 3250000, 31500, 779226, 387972, 427451, 39196, 29342619000, 37657, 50000, 52500,
 ⟨63914739920, 21191161437, 124603296750, [.fl (-31500) 0, .fl 0 387972]⟩,
 ⟨35607739920, 21191161437, 105228031125, [.fl (-31500) 0, .fl 0 387972]⟩,
 ⟨62664739920, 22441161437, 125459162375, [.fl (-31500) 0, .fl 0 387972]⟩,
 ⟨34357739920, 22441161437, 106083574875, [.fl (-31500) 0, .fl 0 387972]⟩⟩)
theorem t1_ok : run lfOK t1 B3_31_R.cL2 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_31_R.cL2 = true := t1_ok

end DHK4.Cover.Cov.B3_31_S1
