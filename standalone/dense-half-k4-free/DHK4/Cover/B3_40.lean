module

public import DHK4.Cover.B3_40_R
public import DHK4.Cover.B3_40_S0
public import DHK4.Cover.B3_40_S1
public import DHK4.Cover.B3_40_S2
public import DHK4.Cover.B3_40_S3
public import DHK4.Cover.B3_40_S4
public import DHK4.Cover.B3_40_S5
public import DHK4.Cover.B3_40_S6
public import DHK4.Cover.B3_40_S7
public import DHK4.Cover.B3_40_S8
public import DHK4.Cover.B3_40_S9
public import DHK4.Cover.B3_40_S10

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_40

def j10 : Tree Lf := .sp 3 (mil 420907) B3_40_S5.t B3_40_S6.t
theorem j10_ok : run lfOK j10 B3_40_R.cR9 = true := run_sp B3_40_S5.ok B3_40_S6.ok
def j9 : Tree Lf := .sp 2 (mil 27694) B3_40_S4.t j10
theorem j9_ok : run lfOK j9 B3_40_R.cL8 = true := run_sp B3_40_S4.ok j10_ok
def j8 : Tree Lf := .sp 3 (mil 433662) j9 B3_40_S7.t
theorem j8_ok : run lfOK j8 B3_40_R.cR7 = true := run_sp j9_ok B3_40_S7.ok
def j7 : Tree Lf := .sp 2 (mil 24280) B3_40_S3.t j8
theorem j7_ok : run lfOK j7 B3_40_R.cL6 = true := run_sp B3_40_S3.ok j8_ok
def j6 : Tree Lf := .sp 3 (mil 459172) j7 B3_40_S8.t
theorem j6_ok : run lfOK j6 B3_40_R.cR5 = true := run_sp j7_ok B3_40_S8.ok
def j5 : Tree Lf := .sp 2 (mil 17453) B3_40_S2.t j6
theorem j5_ok : run lfOK j5 B3_40_R.cL4 = true := run_sp B3_40_S2.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 510191) j5 B3_40_S9.t
theorem j4_ok : run lfOK j4 B3_40_R.cR3 = true := run_sp j5_ok B3_40_S9.ok
def j3 : Tree Lf := .sp 2 (mil 3799) B3_40_S1.t j4
theorem j3_ok : run lfOK j3 B3_40_R.cL2 = true := run_sp B3_40_S1.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 612230) j3 B3_40_S10.t
theorem j2_ok : run lfOK j2 B3_40_R.cR1 = true := run_sp j3_ok B3_40_S10.ok
def j1 : Tree Lf := .sp 3 (mil 408153) B3_40_S0.t j2
theorem j1_ok : run lfOK j1 B3_40_R.k0 = true := run_sp B3_40_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (55000 : ℕ) / 1000000) (1 / 2 + (60000 : ℕ) / 1000000) ((528000 : ℕ) / 1000000) ((531500 : ℕ) / 1000000) :=
  tile_sound B3_40_R.r0 j1 B3_40_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_40
