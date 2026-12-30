module

public import DHK4.Cover.B3_32_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_32_S3

def t1 : Tree Lf := .lf (.sg ⟨(.a (6871/125000)), .q, 46409, false, 111868, 292462, 9149900, 31500, 476436, 414407, 414407, 27643, 44722734000, 93870, 40000, 41250,
 ⟨23293739920, 16015636088, 68878639224, [.fl (-31500) 0, .fl 0 207203, .fl 207203 414407]⟩,
 ⟨15689739920, 16015636088, 64140754824, [.fl (-31500) 0, .fl 0 207203, .fl 207203 310805, .fl 310805 414407]⟩,
 ⟨22668739920, 16640636088, 69268198608, [.fl (-31500) 0, .fl 0 207203, .fl 207203 414407]⟩,
 ⟨15064739920, 16640636088, 64530314208, [.fl (-31500) 0, .fl 0 207203, .fl 207203 310805, .fl 310805 362606, .fl 362606 414407]⟩⟩)
theorem t1_ok : run lfOK t1 B3_32_R.cL6 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_32_R.cL6 = true := t1_ok

end DHK4.Cover.Cov.B3_32_S3
