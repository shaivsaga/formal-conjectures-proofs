module

public import DHK4.Cover.B5_33_R
public import DHK4.Cover.B5_33_S0
public import DHK4.Cover.B5_33_S1

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_33

def j1 : Tree Lf := .sp 2 (mil 5794) B5_33_S0.t B5_33_S1.t
theorem j1_ok : run lfOK j1 B5_33_R.k0 = true := run_sp B5_33_S0.ok B5_33_S1.ok

theorem rect : DHK4.Rect (1 / 2 + (30000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((568000 : ℕ) / 1000000) ((574000 : ℕ) / 1000000) :=
  tile_sound B5_33_R.r0 j1 B5_33_R.root_ok j1_ok

end DHK4.Cover.Cov.B5_33
