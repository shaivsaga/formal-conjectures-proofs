module

public import DHK4.Cover.B3_38_R
public import DHK4.Cover.B3_38_S0
public import DHK4.Cover.B3_38_S1
public import DHK4.Cover.B3_38_S2
public import DHK4.Cover.B3_38_S3
public import DHK4.Cover.B3_38_S4
public import DHK4.Cover.B3_38_S5
public import DHK4.Cover.B3_38_S6
public import DHK4.Cover.B3_38_S7

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_38

def j7 : Tree Lf := .sp 3 (mil 388450) B3_38_S4.t B3_38_S5.t
theorem j7_ok : run lfOK j7 B3_38_R.cR6 = true := run_sp B3_38_S4.ok B3_38_S5.ok
def j6 : Tree Lf := .sp 2 (mil 26451) B3_38_S3.t j7
theorem j6_ok : run lfOK j6 B3_38_R.cL5 = true := run_sp B3_38_S3.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 431611) j6 B3_38_S6.t
theorem j5_ok : run lfOK j5 B3_38_R.cR4 = true := run_sp j6_ok B3_38_S6.ok
def j4 : Tree Lf := .sp 2 (mil 19027) B3_38_S2.t j5
theorem j4_ok : run lfOK j4 B3_38_R.cL3 = true := run_sp B3_38_S2.ok j5_ok
def j3 : Tree Lf := .sp 3 (mil 517934) j4 B3_38_S7.t
theorem j3_ok : run lfOK j3 B3_38_R.cR2 = true := run_sp j4_ok B3_38_S7.ok
def j2 : Tree Lf := .sp 2 (mil 4179) B3_38_S1.t j3
theorem j2_ok : run lfOK j2 B3_38_R.cR1 = true := run_sp B3_38_S1.ok j3_ok
def j1 : Tree Lf := .sp 3 (mil 345289) B3_38_S0.t j2
theorem j1_ok : run lfOK j1 B3_38_R.k0 = true := run_sp B3_38_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (50000 : ℕ) / 1000000) (1 / 2 + (60000 : ℕ) / 1000000) ((535000 : ℕ) / 1000000) ((542000 : ℕ) / 1000000) :=
  tile_sound B3_38_R.r0 j1 B3_38_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_38
