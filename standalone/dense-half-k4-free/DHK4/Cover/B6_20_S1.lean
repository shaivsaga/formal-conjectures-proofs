module

public import DHK4.Cover.B6_20_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_20_S1

def t1 : Tree Lf := .sp 2 (mil (-8964)) (.sp 0 (mil 595000) (.lf (.sc (.core (59400, 59500, 480, 720))))
 (.sp 0 (mil 596000) (.lf (.sc (.core (59500, 59600, 480, 720))))
 (.lf (.sc (.dneg)))))
 (.sp 3 (mil 48591) (.lf (.sc (.z)))
 (.sp 2 (mil (-4136)) (.sp 3 (mil 72886) (.lf (.sc (.z)))
 (.sp 2 (mil (-6550)) (.sp 0 (mil 595000) (.lf (.sc (.core (59400, 59500, 480, 720))))
 (.sp 0 (mil 596000) (.lf (.sc (.core (59500, 59600, 480, 720))))
 (.sp 0 (mil 597000) (.lf (.sc (.core (59600, 59700, 480, 720))))
 (.sp 0 (mil 598000) (.lf (.sc (.core (59700, 59800, 480, 720))))
 (.sp 0 (mil 599000) (.lf (.sc (.core (59800, 59900, 480, 720))))
 (.lf (.sc (.core (59900, 60000, 480, 720)))))))))
 (.sp 3 (mil 85034) (.lf (.sc (.z)))
 (.sp 1 (mil 39500) (.sp 2 (mil (-5343)) (.sp 0 (mil 595000) (.lf (.sc (.core (59400, 59500, 480, 720))))
 (.sp 0 (mil 596000) (.lf (.sc (.core (59500, 59600, 480, 720))))
 (.sp 0 (mil 597000) (.lf (.sc (.core (59600, 59700, 480, 720))))
 (.sp 0 (mil 598000) (.lf (.sc (.core (59700, 59800, 480, 720))))
 (.sp 0 (mil 599000) (.lf (.sc (.core (59800, 59900, 480, 720))))
 (.lf (.sc (.core (59900, 60000, 480, 720)))))))))
 (.lf (.sc (.z))))
 (.sp 0 (mil 595000) (.lf (.sc (.core (59400, 59500, 480, 720))))
 (.sp 0 (mil 596000) (.lf (.sc (.core (59500, 59600, 480, 720))))
 (.sp 0 (mil 597000) (.lf (.sc (.core (59600, 59700, 480, 720))))
 (.sp 0 (mil 598000) (.lf (.sc (.core (59700, 59800, 480, 720))))
 (.sp 0 (mil 599000) (.lf (.sc (.core (59800, 59900, 480, 720))))
 (.lf (.sc (.core (59900, 60000, 480, 720)))))))))))))
 (.lf (.sc (.price .q (-23551/500000) (33/200))))))
theorem t1_ok : run lfOK t1 B6_20_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_20_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B6_20_S1
