module

public import DHK4.Cover.B3_28_R
public import DHK4.Cover.B3_28_S0
public import DHK4.Cover.B3_28_S1

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_28

def j1 : Tree Lf := .sp 3 (mil 408153) B3_28_S0.t B3_28_S1.t
theorem j1_ok : run lfOK j1 B3_28_R.k0 = true := run_sp B3_28_S0.ok B3_28_S1.ok

theorem rect : DHK4.Rect (1 / 2 + (42500 : ℕ) / 1000000) (1 / 2 + (43750 : ℕ) / 1000000) ((528000 : ℕ) / 1000000) ((528875 : ℕ) / 1000000) :=
  tile_sound B3_28_R.r0 j1 B3_28_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_28
