module

public import DHK4.Cover.B5_45_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_45_S0

def t1 : Tree Lf := .sp 3 (mil 100951) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-26132)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 151427) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-21156)) (.lf (.sc (.uneg)))
 (.sp 1 (mil 40000) (.lf (.sc (.walkround (.b (168713/1000000)) (27/200))))
 (.sp 3 (mil 176665) (.lf (.sc (.sum (.b (89201/500000)) (.w (.b (89201/500000)) (37/200)) (93/1000))))
 (.lf (.sc (.sum (.b (168713/1000000)) (.w (.b (168713/1000000)) (37/200)) (93/1000)))))))))
theorem t1_ok : run lfOK t1 B5_45_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_45_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B5_45_S0
