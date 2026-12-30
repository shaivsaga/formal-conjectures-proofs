module

public import DHK4.Cover.B5_42_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_42_S0

def t1 : Tree Lf := .sp 3 (mil 104360) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-24939)) (.lf (.sc (.uneg)))
 (.sp 3 (mil 156540) (.lf (.sc (.uneg)))
 (.sp 2 (mil (-20045)) (.lf (.sc (.uneg)))
 (.sp 1 (mil 40000) (.lf (.sg ⟨(.b (83543/500000)), (.w (.b (83543/500000)) (9/80)), 26500, false, 118500, 307375, 5183300, 86000, 208720, 252914, 392962, 25894, 2799920000, 13415, 30000, 40000,
 ⟨70449739920, 10718469903, 94915815750, [.sh 1 (-86000) 0 50468830000 9747830000 0 0 1 1, .fl 0 252914]⟩,
 ⟨65554739920, 10718469903, 91333360125, [.sh 1 (-86000) 0 50468830000 9747830000 0 0 1 1, .fl 0 252914]⟩,
 ⟨65449739920, 15718469903, 98574807750, [.sh 1 (-86000) 0 50468830000 9747830000 0 0 1 1, .fl 0 252914]⟩,
 ⟨60554739920, 15718469903, 94992659500, [.sh 1 (-86000) 0 50468830000 9747830000 0 0 1 1, .fl 0 252914]⟩⟩))
 (.lf (.sc (.walkround (.b (83543/500000)) (1/8))))))))
theorem t1_ok : run lfOK t1 B5_42_R.cL3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B5_42_R.cL3 = true := t1_ok

end DHK4.Cover.Cov.B5_42_S0
