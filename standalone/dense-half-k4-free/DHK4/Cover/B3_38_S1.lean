module

public import DHK4.Cover.B3_38_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_38_S1

def t1 : Tree Lf := .lf (.sg ⟨(.a (19051/250000)), .triv, (-42000), false, 181147, 332798, 2900000, 42000, 690579, 388796, 439070, 46966, 33183318000, 48052, 50000, 60000,
 ⟨65921739920, 21344181887, 129704093552, [.fl (-42000) 0, .fl 0 194398, .fl 194398 388796]⟩,
 ⟨36225739920, 21344181887, 108450614878, [.fl (-42000) 0, .fl 0 388796]⟩,
 ⟨60921739920, 26344181887, 133282337648, [.fl (-42000) 0, .fl 0 388796]⟩,
 ⟨31225739920, 26344181887, 112029191772, [.fl (-42000) 0, .fl 0 388796]⟩⟩)
theorem t1_ok : run lfOK t1 B3_38_R.cL2 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_38_R.cL2 = true := t1_ok

end DHK4.Cover.Cov.B3_38_S1
