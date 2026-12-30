module

public import DHK4.Cover.B5_45_R
public import DHK4.Cover.B5_45_S0
public import DHK4.Cover.B5_45_S1
public import DHK4.Cover.B5_45_S2
public import DHK4.Cover.B5_45_S3
public import DHK4.Cover.B5_45_S4
public import DHK4.Cover.B5_45_S5
public import DHK4.Cover.B5_45_S6
public import DHK4.Cover.B5_45_S7
public import DHK4.Cover.B5_45_S8
public import DHK4.Cover.B5_45_S9

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_45

def j7 : Tree Lf := .sp 2 (mil (-1251)) B5_45_S3.t B5_45_S4.t
theorem j7_ok : run lfOK j7 B5_45_R.cL6 = true := run_sp B5_45_S3.ok B5_45_S4.ok
def j8 : Tree Lf := .sp 2 (mil (-1251)) B5_45_S5.t B5_45_S6.t
theorem j8_ok : run lfOK j8 B5_45_R.cR6 = true := run_sp B5_45_S5.ok B5_45_S6.ok
def j6 : Tree Lf := .sp 3 (mil 151427) j7 j8
theorem j6_ok : run lfOK j6 B5_45_R.cR5 = true := run_sp j7_ok j8_ok
def j5 : Tree Lf := .sp 2 (mil (-6227)) B5_45_S2.t j6
theorem j5_ok : run lfOK j5 B5_45_R.cR4 = true := run_sp B5_45_S2.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 100951) B5_45_S1.t j5
theorem j4_ok : run lfOK j4 B5_45_R.cR3 = true := run_sp B5_45_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil (-16179)) B5_45_S0.t j4
theorem j3_ok : run lfOK j3 B5_45_R.cL2 = true := run_sp B5_45_S0.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 201903) j3 B5_45_S7.t
theorem j2_ok : run lfOK j2 B5_45_R.cL1 = true := run_sp j3_ok B5_45_S7.ok
def j9 : Tree Lf := .sp 3 (mil 201903) B5_45_S8.t B5_45_S9.t
theorem j9_ok : run lfOK j9 B5_45_R.cR1 = true := run_sp B5_45_S8.ok B5_45_S9.ok
def j1 : Tree Lf := .sp 2 (mil 3726) j2 j9
theorem j1_ok : run lfOK j1 B5_45_R.k0 = true := run_sp j2_ok j9_ok

theorem rect : DHK4.Rect (1 / 2 + (30000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((586000 : ℕ) / 1000000) ((592000 : ℕ) / 1000000) :=
  tile_sound B5_45_R.r0 j1 B5_45_R.root_ok j1_ok

end DHK4.Cover.Cov.B5_45
