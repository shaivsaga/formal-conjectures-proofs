module

public import DHK4.Cover.B5_31_R
public import DHK4.Cover.B5_31_S0
public import DHK4.Cover.B5_31_S1
public import DHK4.Cover.B5_31_S2

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_31

def j2 : Tree Lf := .sp 3 (mil 238252) B5_31_S1.t B5_31_S2.t
theorem j2_ok : run lfOK j2 B5_31_R.cR1 = true := run_sp B5_31_S1.ok B5_31_S2.ok
def j1 : Tree Lf := .sp 2 (mil 6458) B5_31_S0.t j2
theorem j1_ok : run lfOK j1 B5_31_R.k0 = true := run_sp B5_31_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (30000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((562000 : ℕ) / 1000000) ((568000 : ℕ) / 1000000) :=
  tile_sound B5_31_R.r0 j1 B5_31_R.root_ok j1_ok

end DHK4.Cover.Cov.B5_31
