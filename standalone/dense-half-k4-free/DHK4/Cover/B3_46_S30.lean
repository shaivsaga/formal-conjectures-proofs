module

public import DHK4.Cover.B3_46_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_46_S30

def t1 : Tree Lf := .lf (.sg ⟨(.a (2659/40000)), .u, 16224, false, 126671, 312212, 4840800, 29750, 816307, 405525, 427451, 39196, 57407133250, 70326, 50000, 52500,
 ⟨35434739920, 21191161437, 93304031694, [.fl (-29750) 0, .fl 0 405525]⟩,
 ⟨7282739920, 21191161437, 74682459166, [.fl (-29750) 0, .fl 0 405525]⟩,
 ⟨34184739920, 22441161437, 94131081282, [.fl (-29750) 0, .fl 0 405525]⟩,
 ⟨6032739920, 22441161437, 75509508754, [.fl (-29750) 0, .fl 0 405525]⟩⟩)
theorem t1_ok : run lfOK t1 B3_46_R.cR14 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_46_R.cR14 = true := t1_ok

end DHK4.Cover.Cov.B3_46_S30
