module

public import DHK4.Cover.B5_47_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_47_S1

def t1 : Tree Lf := .sp 2 (mil (-9717)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 50475) (.lf (.sc (.z)))
 (.sp 1 (mil 60000) (.sp 2 (mil (-5323)) (.sp 0 (mil 587000) (.lf (.sc (.core (58600, 58700, 530, 720))))
 (.sp 0 (mil 588000) (.lf (.sc (.core (58700, 58800, 530, 720))))
 (.sp 0 (mil 589000) (.lf (.sc (.core (58800, 58900, 530, 720))))
 (.sp 0 (mil 590000) (.lf (.sc (.core (58900, 59000, 530, 720))))
 (.sp 0 (mil 591000) (.lf (.sc (.core (59000, 59100, 480, 720))))
 (.lf (.sc (.dneg))))))))
 (.sp 3 (mil 75713) (.sp 0 (mil 587000) (.lf (.sc (.core (58600, 58700, 530, 720))))
 (.sp 0 (mil 588000) (.lf (.sc (.core (58700, 58800, 530, 720))))
 (.sp 0 (mil 589000) (.lf (.sc (.core (58800, 58900, 530, 720))))
 (.sp 0 (mil 590000) (.lf (.sc (.core (58900, 59000, 530, 720))))
 (.sp 0 (mil 591000) (.lf (.sc (.core (59000, 59100, 480, 720))))
 (.lf (.sc (.dneg))))))))
 (.sp 1 (mil 55000) (.sp 2 (mil (-3126)) (.sp 0 (mil 587000) (.lf (.sc (.core (58600, 58700, 530, 720))))
 (.sp 0 (mil 588000) (.lf (.sc (.core (58700, 58800, 530, 720))))
 (.sp 0 (mil 589000) (.lf (.sc (.core (58800, 58900, 530, 720))))
 (.sp 0 (mil 590000) (.lf (.sc (.core (58900, 59000, 530, 720))))
 (.sp 0 (mil 591000) (.lf (.sc (.core (59000, 59100, 480, 720))))
 (.lf (.sc (.core (59100, 59200, 480, 720)))))))))
 (.lf (.sc (.round .q (-8247/200000)))))
 (.lf (.sc (.sum (.b (73057/500000)) .d (-5213/125000)))))))
 (.lf (.sc (.edge (33/200))))))
theorem t1_ok : run lfOK t1 B5_47_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_47_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B5_47_S1
