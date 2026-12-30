module

public import DHK4.Cover.B3_34_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_34_S9

def t1 : Tree Lf := .lf (.sg ⟨(.a (69963/1000000)), .u, 14567, false, 129148, 311846, 4785500, 29750, 797196, 401162, 431796, 41797, 55812581000, 70012, 52500, 55000,
 ⟨34697739920, 22498751645, 95125810708, [.fl (-29750) 0, .fl 0 401162]⟩,
 ⟨7058739920, 22498751645, 76831053272, [.fl (-29750) 0, .fl 0 401162]⟩,
 ⟨33447739920, 23748751645, 95953138146, [.fl (-29750) 0, .fl 0 401162]⟩,
 ⟨5808739920, 23748751645, 77658380710, [.fl (-29750) 0, .fl 0 401162]⟩⟩)
theorem t1_ok : run lfOK t1 B3_34_R.cR3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_34_R.cR3 = true := t1_ok

end DHK4.Cover.Cov.B3_34_S9
