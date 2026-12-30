module

public import DHK4.Cover.B3_45_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_45_S2

def t1 : Tree Lf := .lf (.sg ⟨(.a (9433/125000)), .q, 8984, false, 136016, 311754, 4599400, 28437, 510191, 396536, 429692, 40498, 32853301467, 64395, 52500, 53750,
 ⟨34570739920, 22470919249, 93722607990, [.fl (-28437) 0, .fl 0 396536]⟩,
 ⟨20809739920, 22470919249, 84633731874, [.fl (-28437) 0, .fl 0 396536]⟩,
 ⟨33945739920, 23095919249, 94135682040, [.fl (-28437) 0, .fl 0 396536]⟩,
 ⟨20184739920, 23095919249, 85046494170, [.fl (-28437) 0, .fl 0 396536]⟩⟩)
theorem t1_ok : run lfOK t1 B3_45_R.cL5 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_45_R.cL5 = true := t1_ok

end DHK4.Cover.Cov.B3_45_S2
