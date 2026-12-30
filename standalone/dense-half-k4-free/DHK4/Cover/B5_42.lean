module

public import DHK4.Cover.B5_42_R
public import DHK4.Cover.B5_42_S0
public import DHK4.Cover.B5_42_S1
public import DHK4.Cover.B5_42_S2
public import DHK4.Cover.B5_42_S3
public import DHK4.Cover.B5_42_S4
public import DHK4.Cover.B5_42_S5
public import DHK4.Cover.B5_42_S6
public import DHK4.Cover.B5_42_S7

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_42

def j6 : Tree Lf := .sp 3 (mil 156540) B5_42_S3.t B5_42_S4.t
theorem j6_ok : run lfOK j6 B5_42_R.cR5 = true := run_sp B5_42_S3.ok B5_42_S4.ok
def j5 : Tree Lf := .sp 2 (mil (-5361)) B5_42_S2.t j6
theorem j5_ok : run lfOK j5 B5_42_R.cR4 = true := run_sp B5_42_S2.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 104360) B5_42_S1.t j5
theorem j4_ok : run lfOK j4 B5_42_R.cR3 = true := run_sp B5_42_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil (-15150)) B5_42_S0.t j4
theorem j3_ok : run lfOK j3 B5_42_R.cL2 = true := run_sp B5_42_S0.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 208720) j3 B5_42_S5.t
theorem j2_ok : run lfOK j2 B5_42_R.cL1 = true := run_sp j3_ok B5_42_S5.ok
def j7 : Tree Lf := .sp 3 (mil 208720) B5_42_S6.t B5_42_S7.t
theorem j7_ok : run lfOK j7 B5_42_R.cR1 = true := run_sp B5_42_S6.ok B5_42_S7.ok
def j1 : Tree Lf := .sp 2 (mil 4428) j2 j7
theorem j1_ok : run lfOK j1 B5_42_R.k0 = true := run_sp j2_ok j7_ok

theorem rect : DHK4.Rect (1 / 2 + (30000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((580000 : ℕ) / 1000000) ((586000 : ℕ) / 1000000) :=
  tile_sound B5_42_R.r0 j1 B5_42_R.root_ok j1_ok

end DHK4.Cover.Cov.B5_42
