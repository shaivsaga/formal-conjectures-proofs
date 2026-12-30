module

public import DHK4.Cover.B5_40_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_40_S0

def t1 : Tree Lf := .sp 3 (mil 119126) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-22646)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 178689) (.lf (.sc (.uneg)))
 (.sp 1 (mil 60000) (.lf (.sc (.sum (.b (171499/1000000)) (.w (.b (171499/1000000)) (29/200)) (77/1000))))
 (.lf (.sc (.sum (.b (171499/1000000)) (.w (.b (171499/1000000)) (17/100)) (51/500)))))))
theorem t1_ok : run lfOK t1 B5_40_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_40_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B5_40_S0
