module

public import DHK4.Cover.B6_30_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_30_S2

def t1 : Tree Lf := .lf (.sc (.price .d (-1351/50000) (3/25)))
theorem t1_ok : run lfOK t1 B6_30_R.cL5 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_30_R.cL5 = true := t1_ok

end DHK4.Cover.Cov.B6_30_S2
