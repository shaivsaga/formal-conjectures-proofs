module

public import DHK4.Cover.B5_48_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_48_S7

def t1 : Tree Lf := .lf (.sc (.price .q (-1801/500000) (13/100)))
theorem t1_ok : run lfOK t1 B5_48_R.cL10 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_48_R.cL10 = true := t1_ok

end DHK4.Cover.Cov.B5_48_S7
