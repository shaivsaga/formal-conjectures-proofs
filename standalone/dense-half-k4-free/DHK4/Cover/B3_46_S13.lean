module

public import DHK4.Cover.B3_46_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_46_S13

def t1 : Tree Lf := .lf (.sg ⟨(.a (893/12500)), .q, 8117, false, 136883, 311971, 4570500, 29750, 612230, 400560, 427451, 39196, 37259842500, 60860, 50000, 52500,
 ⟨35434739920, 21191161437, 92912177658, [.fl (-29750) 0, .fl 0 400560]⟩,
 ⟨21358739920, 21191161437, 83608578496, [.fl (-29750) 0, .fl 0 400560]⟩,
 ⟨34184739920, 22441161437, 93738588837, [.fl (-29750) 0, .fl 0 400560]⟩,
 ⟨20108739920, 22441161437, 84434989675, [.fl (-29750) 0, .fl 0 400560]⟩⟩)
theorem t1_ok : run lfOK t1 B3_46_R.cL15 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_46_R.cL15 = true := t1_ok

end DHK4.Cover.Cov.B3_46_S13
