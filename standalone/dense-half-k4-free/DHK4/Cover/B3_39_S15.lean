module

public import DHK4.Cover.B3_39_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_39_S15

def t1 : Tree Lf := .lf (.sg ⟨(.a (27963/500000)), .q, 44531, false, 110981, 291175, 8992600, 29750, 492552, 414762, 414762, 27651, 44106422000, 89547, 40625, 41250,
 ⟨23158239920, 16332965450, 68835348684, [.fl (-29750) 0, .fl 0 207381, .fl 207381 414762]⟩,
 ⟨15639239920, 16332965450, 64184119234, [.fl (-29750) 0, .fl 0 207381, .fl 207381 311071, .fl 311071 414762]⟩,
 ⟨22845739920, 16645465450, 69028688884, [.fl (-29750) 0, .fl 0 207381, .fl 207381 414762]⟩,
 ⟨15326739920, 16645465450, 64377459434, [.fl (-29750) 0, .fl 0 207381, .fl 207381 311071, .fl 311071 414762]⟩⟩)
theorem t1_ok : run lfOK t1 B3_39_R.cL18 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_39_R.cL18 = true := t1_ok

end DHK4.Cover.Cov.B3_39_S15
