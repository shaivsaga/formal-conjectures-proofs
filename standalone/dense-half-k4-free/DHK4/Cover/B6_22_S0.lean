module

public import DHK4.Cover.B6_22_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_22_S0

def t1 : Tree Lf := .sp 3 (mil 94821) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-29519)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 142232) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-24608)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 165937) (.lf (.sc (.uneg)))
 (.lf (.sc (.sum (.b (8849/50000)) (.w (.b (8849/50000)) (37/200)) (79/1000))))))))
theorem t1_ok : run lfOK t1 B6_22_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_22_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B6_22_S0
