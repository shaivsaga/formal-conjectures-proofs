module

public import DHK4.Cover.B3_45_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_45_S3

def t1 : Tree Lf := .lf (.sg ⟨(.a (36229/500000)), .q, 39952, false, 106918, 297483, 7165500, 28437, 459172, 399542, 429692, 40498, 38282474164, 83373, 52500, 53750,
 ⟨20809739920, 22470919249, 74670122349, [.fl (-28437) 0, .fl 0 399542]⟩,
 ⟨13929739920, 22470919249, 70333712658, [.fl (-28437) 0, .fl 0 399542]⟩,
 ⟨20184739920, 23095919249, 75063989841, [.fl (-28437) 0, .fl 0 399542]⟩,
 ⟨13304739920, 23095919249, 70727877633, [.fl (-28437) 0, .fl 0 399542]⟩⟩)
theorem t1_ok : run lfOK t1 B3_45_R.cL7 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_45_R.cL7 = true := t1_ok

end DHK4.Cover.Cov.B3_45_S3
