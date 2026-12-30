module

public import DHK4.Cover.B3_42_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_42_S9

def t1 : Tree Lf := .lf (.sg ⟨(.a (54701/1000000)), .q, 47794, false, 112477, 293950, 9226000, 33250, 466455, 413799, 413799, 28878, 45492628750, 97529, 40000, 42500,
 ⟨23110739920, 16007358151, 69083599581, [.fl (-33250) 0, .fl 0 206899, .fl 206899 413799]⟩,
 ⟨15421739920, 16007358151, 64259292181, [.fl (-33250) 0, .fl 0 206899, .fl 206899 310349, .fl 310349 413799]⟩,
 ⟨21860739920, 17257358151, 69867858181, [.fl (-33250) 0, .fl 0 206899, .fl 206899 413799]⟩,
 ⟨14171739920, 17257358151, 65043550781, [.fl (-33250) 0, .fl 0 206899, .fl 206899 310349, .fl 310349 362074, .fl 362074 413799]⟩⟩)
theorem t1_ok : run lfOK t1 B3_42_R.cL12 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_42_R.cL12 = true := t1_ok

end DHK4.Cover.Cov.B3_42_S9
