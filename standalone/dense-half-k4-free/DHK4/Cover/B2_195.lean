module

public import DHK4.Cover.B2_195_R
public import DHK4.Cover.B2_195_S0
public import DHK4.Cover.B2_195_S1

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B2_195

def j1 : Tree Lf := .sp 3 (mil 426025) B2_195_S0.t B2_195_S1.t
theorem j1_ok : run lfOK j1 B2_195_R.k0 = true := run_sp B2_195_S0.ok B2_195_S1.ok

theorem rect : DHK4.Rect (1 / 2 + (56500 : ℕ) / 1000000) (1 / 2 + (59750 : ℕ) / 1000000) ((526500 : ℕ) / 1000000) ((527000 : ℕ) / 1000000) :=
  tile_sound B2_195_R.r0 j1 B2_195_R.root_ok j1_ok

end DHK4.Cover.Cov.B2_195
