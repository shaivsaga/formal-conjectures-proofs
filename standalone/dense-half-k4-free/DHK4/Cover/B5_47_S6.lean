module

public import DHK4.Cover.B5_47_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_47_S6

def t1 : Tree Lf := .lf (.sc (.price .q (-15261/1000000) (1/8)))
theorem t1_ok : run lfOK t1 B5_47_R.cL9 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_47_R.cL9 = true := t1_ok

end DHK4.Cover.Cov.B5_47_S6
