module

public import DHK4.Cover.B6_25_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_25_S1

def t1 : Tree Lf := .lf (.sc (.z))
theorem t1_ok : run lfOK t1 B6_25_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_25_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B6_25_S1
