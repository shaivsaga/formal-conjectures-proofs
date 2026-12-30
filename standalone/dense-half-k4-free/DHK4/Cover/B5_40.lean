module

public import DHK4.Cover.B5_40_R
public import DHK4.Cover.B5_40_S0
public import DHK4.Cover.B5_40_S1
public import DHK4.Cover.B5_40_S2
public import DHK4.Cover.B5_40_S3
public import DHK4.Cover.B5_40_S4

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_40

def j4 : Tree Lf := .sp 3 (mil 119126) B5_40_S1.t B5_40_S2.t
theorem j4_ok : run lfOK j4 B5_40_R.cR3 = true := run_sp B5_40_S1.ok B5_40_S2.ok
def j3 : Tree Lf := .sp 2 (mil (-14487)) B5_40_S0.t j4
theorem j3_ok : run lfOK j3 B5_40_R.cL2 = true := run_sp B5_40_S0.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 238252) j3 B5_40_S3.t
theorem j2_ok : run lfOK j2 B5_40_R.cL1 = true := run_sp j3_ok B5_40_S3.ok
def j1 : Tree Lf := .sp 2 (mil 1831) j2 B5_40_S4.t
theorem j1_ok : run lfOK j1 B5_40_R.k0 = true := run_sp j2_ok B5_40_S4.ok

theorem rect : DHK4.Rect (1 / 2 + (50000 : ℕ) / 1000000) (1 / 2 + (70000 : ℕ) / 1000000) ((562000 : ℕ) / 1000000) ((568000 : ℕ) / 1000000) :=
  tile_sound B5_40_R.r0 j1 B5_40_R.root_ok j1_ok

end DHK4.Cover.Cov.B5_40
