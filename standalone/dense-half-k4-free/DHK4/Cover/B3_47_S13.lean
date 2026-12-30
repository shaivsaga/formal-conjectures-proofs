module

public import DHK4.Cover.B3_47_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_47_S13

def t1 : Tree Lf := .lf (.sg ⟨(.a (63581/1000000)), .q, 9865, false, 135135, 311534, 4628800, 31500, 612230, 408419, 422501, 36581, 40100245000, 65499, 45000, 50000,
 ⟨36864739920, 18625017749, 90011557563, [.fl (-31500) 0, .fl 0 204209, .fl 204209 408419]⟩,
 ⟨22089739920, 18625017749, 80259608761, [.fl (-31500) 0, .fl 0 204209, .fl 204209 408419]⟩,
 ⟨34364739920, 21125017749, 91661441627, [.fl (-31500) 0, .fl 0 408419]⟩,
 ⟨19589739920, 21125017749, 81909492825, [.fl (-31500) 0, .fl 0 408419]⟩⟩)
theorem t1_ok : run lfOK t1 B3_47_R.cL15 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_47_R.cL15 = true := t1_ok

end DHK4.Cover.Cov.B3_47_S13
