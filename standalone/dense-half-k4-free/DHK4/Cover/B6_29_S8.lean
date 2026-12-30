module

public import DHK4.Cover.B6_29_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_29_S8

def t1 : Tree Lf := .lf (.sc (.price .q (-9343/1000000) (3/25)))
theorem t1_ok : run lfOK t1 B6_29_R.cL11 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_29_R.cL11 = true := t1_ok

end DHK4.Cover.Cov.B6_29_S8
