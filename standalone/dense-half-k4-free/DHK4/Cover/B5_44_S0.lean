module

public import DHK4.Cover.B5_44_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_44_S0

def t1 : Tree Lf := .sp 3 (mil 113247) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-23776)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 169871) (.lf (.sc (.uneg)))
 (.sp 1 (mil 60000) (.lf (.sc (.sum (.b (43307/250000)) (.w (.b (43307/250000)) (17/100)) (12/125))))
 (.lf (.sc (.sum (.b (43307/250000)) (.w (.b (43307/250000)) (37/200)) (111/1000)))))))
theorem t1_ok : run lfOK t1 B5_44_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_44_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B5_44_S0
