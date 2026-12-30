module

public import DHK4.Cover.B6_23_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_23_S3

def t1 : Tree Lf := .sp 2 (mil (-6934)) (.lf (.sc (.edge (33/200))))
 (.sp 3 (mil 113773) (.lf (.sc (.edge (4/25))))
 (.sp 2 (mil (-4377)) (.lf (.sc (.edge (4/25))))
 (.lf (.sc (.round .q (-49847/1000000))))))
theorem t1_ok : run lfOK t1 B6_23_R.cL6 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_23_R.cL6 = true := t1_ok

end DHK4.Cover.Cov.B6_23_S3
