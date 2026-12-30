module

public import DHK4.Cover.B3_37_R
public import DHK4.Cover.B3_37_S0
public import DHK4.Cover.B3_37_S1

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_37

def j1 : Tree Lf := .sp 3 (mil 373164) B3_37_S0.t B3_37_S1.t
theorem j1_ok : run lfOK j1 B3_37_R.k0 = true := run_sp B3_37_S0.ok B3_37_S1.ok

theorem rect : DHK4.Rect (1 / 2 + (45000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((531500 : ℕ) / 1000000) ((535000 : ℕ) / 1000000) :=
  tile_sound B3_37_R.r0 j1 B3_37_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_37
