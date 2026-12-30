module

public import DHK4.Cover.B6_20_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_20_S0

def t1 : Tree Lf := .sp 3 (mil 97182) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-28274)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 145773) (.lf (.sc (.uneg)))
 (.lf (.sc (.sum (.b (35047/200000)) (.w (.b (35047/200000)) (37/200)) (17/200))))))
theorem t1_ok : run lfOK t1 B6_20_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_20_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B6_20_S0
