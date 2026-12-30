module

public import DHK4.Cover.B3_45_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_45_S4

def t1 : Tree Lf := .lf (.sg ⟨(.a (35531/500000)), .q, 58167, true, 109045, 305113, 6979800, 28437, 433662, 400938, 429692, 40498, 40997046294, 94537, 52500, 53750,
 ⟨13929739920, 22470919249, 71973853465, [.fl (-28437) 0, .fl 0 58167, .pl 58167 400938]⟩,
 ⟨10489739920, 22470919249, 69750189921, [.fl (-28437) 0, .fl 0 58167, .pl 58167 400938]⟩,
 ⟨13304739920, 23095919249, 72378128190, [.fl (-28437) 0, .fl 0 58167, .pl 58167 400938]⟩,
 ⟨9864739920, 23095919249, 70154159533, [.fl (-28437) 0, .fl 0 58167, .pl 58167 400938]⟩⟩)
theorem t1_ok : run lfOK t1 B3_45_R.cL9 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_45_R.cL9 = true := t1_ok

end DHK4.Cover.Cov.B3_45_S4
