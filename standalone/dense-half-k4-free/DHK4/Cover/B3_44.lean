module

public import DHK4.Cover.B3_44_R
public import DHK4.Cover.B3_44_S0
public import DHK4.Cover.B3_44_S1
public import DHK4.Cover.B3_44_S2
public import DHK4.Cover.B3_44_S3
public import DHK4.Cover.B3_44_S4
public import DHK4.Cover.B3_44_S5
public import DHK4.Cover.B3_44_S6
public import DHK4.Cover.B3_44_S7
public import DHK4.Cover.B3_44_S8
public import DHK4.Cover.B3_44_S9
public import DHK4.Cover.B3_44_S10

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_44

def j3 : Tree Lf := .sp 3 (mil 172644) B3_44_S1.t B3_44_S2.t
theorem j3_ok : run lfOK j3 B3_44_R.cR2 = true := run_sp B3_44_S1.ok B3_44_S2.ok
def j2 : Tree Lf := .sp 2 (mil 6425) B3_44_S0.t j3
theorem j2_ok : run lfOK j2 B3_44_R.cL1 = true := run_sp B3_44_S0.ok j3_ok
def j10 : Tree Lf := .sp 2 (mil 34375) B3_44_S6.t B3_44_S7.t
theorem j10_ok : run lfOK j10 B3_44_R.cL9 = true := run_sp B3_44_S6.ok B3_44_S7.ok
def j9 : Tree Lf := .sp 3 (mil 388450) j10 B3_44_S8.t
theorem j9_ok : run lfOK j9 B3_44_R.cR8 = true := run_sp j10_ok B3_44_S8.ok
def j8 : Tree Lf := .sp 2 (mil 30382) B3_44_S5.t j9
theorem j8_ok : run lfOK j8 B3_44_R.cL7 = true := run_sp B3_44_S5.ok j9_ok
def j7 : Tree Lf := .sp 3 (mil 431611) j8 B3_44_S9.t
theorem j7_ok : run lfOK j7 B3_44_R.cR6 = true := run_sp j8_ok B3_44_S9.ok
def j6 : Tree Lf := .sp 2 (mil 22396) B3_44_S4.t j7
theorem j6_ok : run lfOK j6 B3_44_R.cL5 = true := run_sp B3_44_S4.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 517934) j6 B3_44_S10.t
theorem j5_ok : run lfOK j5 B3_44_R.cR4 = true := run_sp j6_ok B3_44_S10.ok
def j4 : Tree Lf := .sp 2 (mil 6425) B3_44_S3.t j5
theorem j4_ok : run lfOK j4 B3_44_R.cR1 = true := run_sp B3_44_S3.ok j5_ok
def j1 : Tree Lf := .sp 3 (mil 345289) j2 j4
theorem j1_ok : run lfOK j1 B3_44_R.k0 = true := run_sp j2_ok j4_ok

theorem rect : DHK4.Rect (1 / 2 + (40000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((535000 : ℕ) / 1000000) ((542000 : ℕ) / 1000000) :=
  tile_sound B3_44_R.r0 j1 B3_44_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_44
