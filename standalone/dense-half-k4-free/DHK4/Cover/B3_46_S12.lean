module

public import DHK4.Cover.B3_46_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_46_S12

def t1 : Tree Lf := .lf (.sg ⟨(.b (82511/1000000)), .triv, (-29750), false, 174750, 321438, 3308300, 29750, 816307, 389489, 427451, 39196, 29255133250, 35839, 50000, 52500,
 ⟨63586739920, 21191161437, 123879348012, [.fl (-29750) 0, .fl 0 389489]⟩,
 ⟨35434739920, 21191161437, 104707499940, [.fl (-29750) 0, .fl 0 389489]⟩,
 ⟨62336739920, 22441161437, 124730837274, [.fl (-29750) 0, .fl 0 389489]⟩,
 ⟨34184739920, 22441161437, 105558989202, [.fl (-29750) 0, .fl 0 389489]⟩⟩)
theorem t1_ok : run lfOK t1 B3_46_R.cL13 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_46_R.cL13 = true := t1_ok

end DHK4.Cover.Cov.B3_46_S12
