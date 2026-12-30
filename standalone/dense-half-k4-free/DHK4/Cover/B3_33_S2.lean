module

public import DHK4.Cover.B3_33_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_33_S2

def t1 : Tree Lf := .lf (.sg ⟨(.a (75467/1000000)), .q, 7504, false, 137496, 312124, 4550100, 28875, 604959, 396096, 429692, 40498, 35788191125, 59159, 52500, 53750,
 ⟨34614739920, 22470919249, 94197763832, [.fl (-28875) 0, .fl 0 396096]⟩,
 ⟨20834739920, 22470919249, 85076876304, [.fl (-28875) 0, .fl 0 396096]⟩,
 ⟨33989739920, 23095919249, 94611328132, [.fl (-28875) 0, .fl 0 396096]⟩,
 ⟨20209739920, 23095919249, 85490440604, [.fl (-28875) 0, .fl 0 396096]⟩⟩)
theorem t1_ok : run lfOK t1 B3_33_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_33_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B3_33_S2
