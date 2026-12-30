module

public import DHK4.Cover.B3_47_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_47_S12

def t1 : Tree Lf := .lf (.sg ⟨(.b (18989/250000)), .triv, (-31500), false, 176500, 321875, 3250000, 31500, 816307, 396044, 422501, 36581, 31753670500, 38900, 45000, 50000,
 ⟨66414739920, 18625017749, 122969486500, [.fl (-31500) 0, .fl 0 396044]⟩,
 ⟨36864739920, 18625017749, 102818180250, [.fl (-31500) 0, .fl 0 198022, .fl 198022 396044]⟩,
 ⟨63914739920, 21125017749, 124674136500, [.fl (-31500) 0, .fl 0 396044]⟩,
 ⟨34364739920, 21125017749, 104522830250, [.fl (-31500) 0, .fl 0 396044]⟩⟩)
theorem t1_ok : run lfOK t1 B3_47_R.cL13 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_47_R.cL13 = true := t1_ok

end DHK4.Cover.Cov.B3_47_S12
