module

public import DHK4.Cover.B6_21_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_21_S1

def t1 : Tree Lf := .lf (.sc (.sum (.b (70897/500000)) .d (-39999/1000000)))
theorem t1_ok : run lfOK t1 B6_21_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_21_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B6_21_S1
