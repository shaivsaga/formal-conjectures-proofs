module

public import DHK4.Cover.B5_41_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_41_S1

def t1 : Tree Lf := .sp 2 (mil (-6531)) (.sp 3 (mil 49026) (.lf (.sc (.z)))
 (.sp 2 (mil (-11533)) (.lf (.sc (.uneg)))
 (.sp 1 (mil 40000) (.sp 3 (mil 73539) (.lf (.sc (.z)))
 (.sp 2 (mil (-9032)) (.sp 1 (mil 35000) (.lf (.sc (.sum (.b (88963/500000)) (.w (.b (88963/500000)) (37/200)) (91/1000))))
 (.sp 0 (mil 593000) (.lf (.sc (.core (59200, 59300, 480, 720))))
 (.lf (.sc (.core (59300, 59400, 480, 720))))))
 (.sp 1 (mil 35000) (.lf (.sc (.sum (.b (20943/125000)) (.w (.b (20943/125000)) (37/200)) (91/1000))))
 (.sp 3 (mil 85795) (.lf (.sc (.z)))
 (.sp 2 (mil (-7782)) (.sp 0 (mil 593000) (.lf (.sc (.core (59200, 59300, 480, 720))))
 (.lf (.sc (.core (59300, 59400, 480, 720)))))
 (.sp 1 (mil 37500) (.lf (.sc (.sum (.b (20943/125000)) (.w (.b (20943/125000)) (37/200)) (91/1000))))
 (.sp 0 (mil 593000) (.lf (.sc (.core (59200, 59300, 480, 720))))
 (.lf (.sc (.core (59300, 59400, 480, 720)))))))))))
 (.sp 0 (mil 593000) (.lf (.sc (.core (59200, 59300, 480, 720))))
 (.lf (.sc (.core (59300, 59400, 480, 720))))))))
 (.sp 3 (mil 49026) (.lf (.sc (.z)))
 (.sp 2 (mil (-1529)) (.sp 1 (mil 40000) (.sp 3 (mil 73539) (.lf (.sc (.z)))
 (.sp 2 (mil (-4030)) (.sp 1 (mil 35000) (.lf (.sc (.z)))
 (.sp 3 (mil 85795) (.lf (.sc (.z)))
 (.sp 2 (mil (-5281)) (.sp 1 (mil 37500) (.lf (.sc (.sum (.b (162591/1000000)) (.w (.b (162591/1000000)) (37/200)) (91/1000))))
 (.sp 3 (mil 91923) (.lf (.sc (.z)))
 (.sp 2 (mil (-5906)) (.sp 0 (mil 593000) (.lf (.sc (.core (59200, 59300, 480, 720))))
 (.lf (.sc (.core (59300, 59400, 480, 720)))))
 (.sp 1 (mil 38750) (.lf (.sc (.sum (.b (162591/1000000)) (.w (.b (162591/1000000)) (37/200)) (91/1000))))
 (.sp 0 (mil 593000) (.lf (.sc (.core (59200, 59300, 480, 720))))
 (.lf (.sc (.core (59300, 59400, 480, 720)))))))))
 (.lf (.sc (.price .q (-11631/200000) (33/200)))))))
 (.lf (.sc (.z)))))
 (.sp 3 (mil 73539) (.lf (.sc (.z)))
 (.sp 2 (mil (-4030)) (.sp 1 (mil 45000) (.sp 3 (mil 85795) (.lf (.sc (.z)))
 (.sp 2 (mil (-5281)) (.sp 0 (mil 593000) (.lf (.sc (.core (59200, 59300, 480, 720))))
 (.lf (.sc (.core (59300, 59400, 480, 720)))))
 (.lf (.sc (.round .q (-7693/125000))))))
 (.sp 0 (mil 593000) (.lf (.sc (.core (59200, 59300, 480, 720))))
 (.lf (.sc (.core (59300, 59400, 480, 720))))))
 (.lf (.sc (.price .q (-49871/1000000) (33/200)))))))
 (.lf (.sc (.price .q (-9461/500000) (4/25))))))
theorem t1_ok : run lfOK t1 B5_41_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_41_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B5_41_S1
