module

public import DHK4.Cover.B3_45_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_45_S1

def t1 : Tree Lf := .lf (.sg ⟨(.b (12827/125000)), .triv, (-28437), false, 173437, 321110, 3352100, 28437, 612230, 369384, 429692, 40498, 21993984510, 35925, 52500, 53750,
 ⟨62092739920, 22470919249, 124135447227, [.fl (-28437) 0, .fl 0 369384]⟩,
 ⟨34570739920, 22470919249, 105411523127, [.fl (-28437) 0, .fl 0 369384]⟩,
 ⟨61467739920, 23095919249, 124560596867, [.fl (-28437) 0, .fl 0 369384]⟩,
 ⟨33945739920, 23095919249, 105836993877, [.fl (-28437) 0, .fl 0 369384]⟩⟩)
theorem t1_ok : run lfOK t1 B3_45_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_45_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B3_45_S1
