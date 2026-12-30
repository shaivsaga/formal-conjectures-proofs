module

public import DHK4.Cover.B6_23_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_23_S2

def t1 : Tree Lf := .sp 3 (mil 136528) (.lf (.sc (.dneg)))
 (.sp 2 (mil (-17162)) (.sp 3 (mil 159283) (.lf (.sc (.dneg)))
 (.sp 2 (mil (-19719)) (.lf (.sc (.dneg)))
 (.sp 1 (mil 39500) (.sp 3 (mil 170660) (.lf (.sc (.dneg)))
 (.lf (.sc (.sum (.b (1597/10000)) (.w (.b (1597/10000)) (37/200)) (13/200)))))
 (.lf (.sc (.edge (17/100)))))))
 (.sp 3 (mil 159283) (.lf (.sc (.sum (.b (150779/1000000)) .d (-4127/50000))))
 (.sp 2 (mil (-14605)) (.sp 1 (mil 39500) (.sp 3 (mil 170660) (.lf (.sc (.round .d (-93917/1000000))))
 (.lf (.sc (.sum (.b (75073/500000)) (.w (.b (75073/500000)) (37/200)) (13/200)))))
 (.sp 3 (mil 170660) (.lf (.sc (.edge (17/100))))
 (.sp 2 (mil (-15884)) (.lf (.sc (.edge (17/100))))
 (.sp 0 (mil 616000) (.lf (.sc (.sum (.b (30563/200000)) (.w (.b (30563/200000)) (37/200)) (69/1000))))
 (.lf (.sc (.edge (17/100))))))))
 (.sp 1 (mil 39500) (.sp 3 (mil 170660) (.sp 2 (mil (-13327)) (.sp 0 (mil 616000) (.lf (.sc (.sum (.b (15297/100000)) (.w (.b (15297/100000)) (37/200)) (69/1000))))
 (.lf (.sc (.edge (17/100)))))
 (.sp 0 (mil 616000) (.lf (.sc (.sum (.b (148303/1000000)) (.w (.b (148303/1000000)) (37/200)) (69/1000))))
 (.lf (.sc (.edge (33/200))))))
 (.lf (.sc (.sum (.b (28213/200000)) (.w (.b (28213/200000)) (17/200)) (-7/200)))))
 (.sp 3 (mil 170660) (.lf (.sc (.edge (33/200))))
 (.sp 2 (mil (-13327)) (.sp 0 (mil 616000) (.lf (.sc (.sum (.b (29631/200000)) (.w (.b (29631/200000)) (37/200)) (69/1000))))
 (.lf (.sc (.edge (33/200)))))
 (.sp 0 (mil 616000) (.lf (.sc (.sum (.b (143607/1000000)) (.w (.b (143607/1000000)) (37/200)) (69/1000))))
 (.lf (.sc (.edge (33/200)))))))))))
theorem t1_ok : run lfOK t1 B6_23_R.cL5 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_23_R.cL5 = true := t1_ok

end DHK4.Cover.Cov.B6_23_S2
