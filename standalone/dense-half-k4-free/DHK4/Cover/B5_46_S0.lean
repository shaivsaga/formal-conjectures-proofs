module

public import DHK4.Cover.B5_46_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_46_S0

def t1 : Tree Lf := .sp 3 (mil 108403) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-24928)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 162604) (.lf (.sc (.uneg)))
 (.sp 1 (mil 60000) (.lf (.sc (.sum (.b (174953/1000000)) (.w (.b (174953/1000000)) (17/100)) (9/100))))
 (.lf (.sc (.sum (.b (174953/1000000)) (.w (.b (174953/1000000)) (17/100)) (9/100)))))))
theorem t1_ok : run lfOK t1 B5_46_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_46_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B5_46_S0
