module

public import DHK4.Cover.B6_28_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_28_S2

def t1 : Tree Lf := .sp 2 (mil 1954) (.sp 1 (mil 60000) (.sp 3 (mil 118526) (.lf (.sc (.edge (31/200))))
 (.sp 2 (mil (-340)) (.lf (.sc (.round .q (-37199/1000000))))
 (.lf (.sc (.round .q (-2401/500000))))))
 (.lf (.sc (.edge (7/50)))))
 (.sp 1 (mil 60000) (.sp 3 (mil 118526) (.lf (.sc (.round .q (3297/200000))))
 (.sp 2 (mil 4248) (.lf (.sc (.round .q (6869/500000))))
 (.lf (.sc (.round .q (14933/500000))))))
 (.lf (.sc (.round .q (6869/500000)))))
theorem t1_ok : run lfOK t1 B6_28_R.cL6 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_28_R.cL6 = true := t1_ok

end DHK4.Cover.Cov.B6_28_S2
