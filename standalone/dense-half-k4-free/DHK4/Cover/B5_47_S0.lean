module

public import DHK4.Cover.B5_47_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_47_S0

def t1 : Tree Lf := .sp 3 (mil 100951) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-27295)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 151427) (.lf (.sc (.uneg)))
 (.sp 1 (mil 60000) (.sp 2 (mil (-22901)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 176665) (.lf (.sc (.uneg)))
 (.lf (.sc (.sum (.b (22303/125000)) (.w (.b (22303/125000)) (37/200)) (93/1000))))))
 (.sp 0 (mil 587000) (.lf (.sc (.uneg)))
 (.sp 0 (mil 588000) (.lf (.sc (.uneg)))
 (.sp 0 (mil 589000) (.lf (.sc (.uneg)))
 (.sp 0 (mil 590000) (.lf (.sc (.uneg)))
 (.sp 0 (mil 591000) (.lf (.sc (.uneg)))
 (.lf (.sc (.dneg)))))))))))
theorem t1_ok : run lfOK t1 B5_47_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_47_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B5_47_S0
