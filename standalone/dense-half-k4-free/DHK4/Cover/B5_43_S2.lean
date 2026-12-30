module

public import DHK4.Cover.B5_43_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_43_S2

def t1 : Tree Lf := .lf (.sc (.z))
theorem t1_ok : run lfOK t1 B5_43_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_43_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B5_43_S2
