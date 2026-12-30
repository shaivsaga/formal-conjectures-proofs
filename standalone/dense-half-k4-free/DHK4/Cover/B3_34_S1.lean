module

public import DHK4.Cover.B3_34_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_34_S1

def t1 : Tree Lf := .lf (.sg ⟨(.b (42701/500000)), .triv, (-29750), false, 174750, 321438, 3308300, 29750, 797196, 385723, 431796, 41797, 28173581000, 35341, 52500, 55000,
 ⟨62336739920, 22498751645, 124698231750, [.fl (-29750) 0, .fl 0 385723]⟩,
 ⟨34697739920, 22498751645, 105840750042, [.fl (-29750) 0, .fl 0 385723]⟩,
 ⟨61086739920, 23748751645, 125551006764, [.fl (-29750) 0, .fl 0 385723]⟩,
 ⟨33447739920, 23748751645, 106693525056, [.fl (-29750) 0, .fl 0 385723]⟩⟩)
theorem t1_ok : run lfOK t1 B3_34_R.cL2 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_34_R.cL2 = true := t1_ok

end DHK4.Cover.Cov.B3_34_S1
