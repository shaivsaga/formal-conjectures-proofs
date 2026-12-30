module

public import DHK4.Cover.B6_23_R
public import DHK4.Cover.B6_23_S0
public import DHK4.Cover.B6_23_S1
public import DHK4.Cover.B6_23_S2
public import DHK4.Cover.B6_23_S3
public import DHK4.Cover.B6_23_S4
public import DHK4.Cover.B6_23_S5
public import DHK4.Cover.B6_23_S6
public import DHK4.Cover.B6_23_S7
public import DHK4.Cover.B6_23_S8
public import DHK4.Cover.B6_23_S9
public import DHK4.Cover.B6_23_S10
public import DHK4.Cover.B6_23_S11
public import DHK4.Cover.B6_23_S12
public import DHK4.Cover.B6_23_S13
public import DHK4.Cover.B6_23_S14

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_23

def j7 : Tree Lf := .sp 2 (mil (-6934)) B6_23_S4.t B6_23_S5.t
theorem j7_ok : run lfOK j7 B6_23_R.cR6 = true := run_sp B6_23_S4.ok B6_23_S5.ok
def j6 : Tree Lf := .sp 3 (mil 136528) B6_23_S3.t j7
theorem j6_ok : run lfOK j6 B6_23_R.cR5 = true := run_sp B6_23_S3.ok j7_ok
def j5 : Tree Lf := .sp 2 (mil (-12048)) B6_23_S2.t j6
theorem j5_ok : run lfOK j5 B6_23_R.cR4 = true := run_sp B6_23_S2.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 91019) B6_23_S1.t j5
theorem j4_ok : run lfOK j4 B6_23_R.cR3 = true := run_sp B6_23_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil (-22275)) B6_23_S0.t j4
theorem j3_ok : run lfOK j3 B6_23_R.cL2 = true := run_sp B6_23_S0.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 182038) j3 B6_23_S6.t
theorem j2_ok : run lfOK j2 B6_23_R.cL1 = true := run_sp j3_ok B6_23_S6.ok
def j14 : Tree Lf := .sp 3 (mil 204792) B6_23_S11.t B6_23_S12.t
theorem j14_ok : run lfOK j14 B6_23_R.cR13 = true := run_sp B6_23_S11.ok B6_23_S12.ok
def j13 : Tree Lf := .sp 2 (mil 33976) B6_23_S10.t j14
theorem j13_ok : run lfOK j13 B6_23_R.cL12 = true := run_sp B6_23_S10.ok j14_ok
def j12 : Tree Lf := .sp 3 (mil 227547) j13 B6_23_S13.t
theorem j12_ok : run lfOK j12 B6_23_R.cR11 = true := run_sp j13_ok B6_23_S13.ok
def j11 : Tree Lf := .sp 2 (mil 28862) B6_23_S9.t j12
theorem j11_ok : run lfOK j11 B6_23_R.cL10 = true := run_sp B6_23_S9.ok j12_ok
def j10 : Tree Lf := .sp 3 (mil 273057) j11 B6_23_S14.t
theorem j10_ok : run lfOK j10 B6_23_R.cR9 = true := run_sp j11_ok B6_23_S14.ok
def j9 : Tree Lf := .sp 2 (mil 18635) B6_23_S8.t j10
theorem j9_ok : run lfOK j9 B6_23_R.cR8 = true := run_sp B6_23_S8.ok j10_ok
def j8 : Tree Lf := .sp 3 (mil 182038) B6_23_S7.t j9
theorem j8_ok : run lfOK j8 B6_23_R.cR1 = true := run_sp B6_23_S7.ok j9_ok
def j1 : Tree Lf := .sp 2 (mil (-1820)) j2 j8
theorem j1_ok : run lfOK j1 B6_23_R.k0 = true := run_sp j2_ok j8_ok

theorem rect : DHK4.Rect (1 / 2 + (36000 : ℕ) / 1000000) (1 / 2 + (43000 : ℕ) / 1000000) ((612000 : ℕ) / 1000000) ((620000 : ℕ) / 1000000) :=
  tile_sound B6_23_R.r0 j1 B6_23_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_23
