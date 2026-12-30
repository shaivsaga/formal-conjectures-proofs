module

public import DHK4.Cover.B6_25_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_25_S2

def t1 : Tree Lf := .sp 2 (mil 2560) (.sp 3 (mil 115980) (.lf (.sc (.edge (31/200))))
 (.sp 2 (mil 152) (.lf (.sc (.round .q (-13953/500000))))
 (.lf (.sc (.round .q (273/250000))))))
 (.sp 3 (mil 115980) (.lf (.sc (.round .q (2759/125000))))
 (.sp 2 (mil 4967) (.lf (.sc (.round .q (18393/1000000))))
 (.lf (.sc (.round .q (4461/125000))))))
theorem t1_ok : run lfOK t1 B6_25_R.cL6 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B6_25_R.cL6 = true := t1_ok

end DHK4.Cover.Cov.B6_25_S2
