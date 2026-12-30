module

public import DHK4.Cover.B5_48_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_48_S0

def t1 : Tree Lf := .sp 3 (mil 104360) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-26101)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 156540) (.lf (.sc (.uneg)))
 (.sp 1 (mil 60000) (.lf (.sc (.sum (.b (88341/500000)) (.w (.b (88341/500000)) (17/100)) (21/250))))
 (.sp 0 (mil 581000) (.lf (.sc (.uneg)))
 (.sp 0 (mil 582000) (.lf (.sc (.uneg)))
 (.sp 0 (mil 583000) (.lf (.sc (.uneg)))
 (.sp 0 (mil 584000) (.lf (.sc (.core (58300, 58400, 530, 720))))
 (.sp 0 (mil 585000) (.lf (.sc (.core (58400, 58500, 530, 720))))
 (.lf (.sc (.core (58500, 58600, 530, 720))))))))))))
theorem t1_ok : run lfOK t1 B5_48_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_48_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B5_48_S0
