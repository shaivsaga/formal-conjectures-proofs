module

public import DHK4.Cover.B6_29_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_29_S1

def t1 : Tree Lf := .sp 2 (mil (-10049)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 48591) (.lf (.sc (.z)))
 (.sp 2 (mil (-5402)) (.sp 0 (mil 595000) (.lf (.sc (.core (59400, 59500, 480, 720))))
 (.sp 0 (mil 596000) (.lf (.sc (.core (59500, 59600, 480, 720))))
 (.lf (.sc (.dneg)))))
 (.sp 3 (mil 72886) (.lf (.sc (.z)))
 (.sp 2 (mil (-3079)) (.sp 0 (mil 595000) (.lf (.sc (.core (59400, 59500, 480, 720))))
 (.sp 0 (mil 596000) (.lf (.sc (.core (59500, 59600, 480, 720))))
 (.sp 0 (mil 597000) (.lf (.sc (.core (59600, 59700, 480, 720))))
 (.sp 0 (mil 598000) (.lf (.sc (.core (59700, 59800, 480, 720))))
 (.sp 0 (mil 599000) (.lf (.sc (.core (59800, 59900, 480, 720))))
 (.lf (.sc (.core (59900, 60000, 480, 720)))))))))
 (.lf (.sc (.round .q (-19051/500000))))))))
theorem t1_ok : run lfOK t1 B6_29_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_29_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B6_29_S1
