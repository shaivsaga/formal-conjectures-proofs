module

public import DHK4.Cover.B3_43_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_43_S15

def t1 : Tree Lf := .lf (.sg ⟨(.a (27529/500000)), .q, 45999, false, 111298, 291725, 9159300, 30625, 481654, 414755, 414755, 27026, 44490653750, 92371, 40000, 40625,
 ⟨23248739920, 16020370252, 68621870341, [.fl (-30625) 0, .fl 0 207377, .fl 207377 414755]⟩,
 ⟨15664739920, 16020370252, 63912553666, [.fl (-30625) 0, .fl 0 207377, .fl 207377 311066, .fl 311066 362910, .fl 362910 414755]⟩,
 ⟨22936239920, 16332870252, 68815867466, [.fl (-30625) 0, .fl 0 207377, .fl 207377 414755]⟩,
 ⟨15352239920, 16332870252, 64106550791, [.fl (-30625) 0, .fl 0 207377, .fl 207377 311066, .fl 311066 362910, .fl 362910 414755]⟩⟩)
theorem t1_ok : run lfOK t1 B3_43_R.cL18 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_43_R.cL18 = true := t1_ok

end DHK4.Cover.Cov.B3_43_S15
