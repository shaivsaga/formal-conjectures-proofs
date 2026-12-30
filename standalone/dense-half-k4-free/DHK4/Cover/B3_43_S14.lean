module

public import DHK4.Cover.B3_43_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_43_S14

def t1 : Tree Lf := .lf (.sg ⟨(.a (57343/1000000)), .q, 12092, false, 132908, 310977, 4703000, 30625, 577985, 412470, 412470, 26973, 39856790625, 68959, 40000, 40625,
 ⟨38415739920, 15989233870, 86951325452, [.fl (-30625) 0, .fl 0 206235, .fl 206235 412470]⟩,
 ⟨23248739920, 15989233870, 76912054961, [.fl (-30625) 0, .fl 0 206235, .fl 206235 412470]⟩,
 ⟨38103239920, 16301733870, 87158125157, [.fl (-30625) 0, .fl 0 206235, .fl 206235 412470]⟩,
 ⟨22936239920, 16301733870, 77118854666, [.fl (-30625) 0, .fl 0 206235, .fl 206235 412470]⟩⟩)
theorem t1_ok : run lfOK t1 B3_43_R.cL16 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_43_R.cL16 = true := t1_ok

end DHK4.Cover.Cov.B3_43_S14
