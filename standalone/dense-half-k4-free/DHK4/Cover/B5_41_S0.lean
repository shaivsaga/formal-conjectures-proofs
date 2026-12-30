module

public import DHK4.Cover.B5_41_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_41_S0

def t1 : Tree Lf := .sp 3 (mil 98052) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-26538)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 147078) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-21536)) (.lf (.sc (.uneg)))
 (.sp 1 (mil 40000) (.lf (.sc (.sum (.b (34147/200000)) (.w (.b (34147/200000)) (37/200)) (91/1000))))
 (.lf (.sc (.sum (.b (34147/200000)) (.w (.b (34147/200000)) (37/200)) (91/1000))))))))
theorem t1_ok : run lfOK t1 B5_41_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_41_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B5_41_S0
