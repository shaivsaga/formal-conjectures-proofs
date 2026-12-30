module

public import DHK4.Cover.B6_22_R
public import DHK4.Cover.B6_22_S0
public import DHK4.Cover.B6_22_S1
public import DHK4.Cover.B6_22_S2
public import DHK4.Cover.B6_22_S3
public import DHK4.Cover.B6_22_S4
public import DHK4.Cover.B6_22_S5
public import DHK4.Cover.B6_22_S6
public import DHK4.Cover.B6_22_S7
public import DHK4.Cover.B6_22_S8

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_22

def j8 : Tree Lf := .sp 3 (mil 165937) B6_22_S5.t B6_22_S6.t
theorem j8_ok : run lfOK j8 B6_22_R.cR7 = true := run_sp B6_22_S5.ok B6_22_S6.ok
def j7 : Tree Lf := .sp 2 (mil (-4962)) B6_22_S4.t j8
theorem j7_ok : run lfOK j7 B6_22_R.cR6 = true := run_sp B6_22_S4.ok j8_ok
def j6 : Tree Lf := .sp 3 (mil 142232) B6_22_S3.t j7
theorem j6_ok : run lfOK j6 B6_22_R.cR5 = true := run_sp B6_22_S3.ok j7_ok
def j5 : Tree Lf := .sp 2 (mil (-9873)) B6_22_S2.t j6
theorem j5_ok : run lfOK j5 B6_22_R.cR4 = true := run_sp B6_22_S2.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 94821) B6_22_S1.t j5
theorem j4_ok : run lfOK j4 B6_22_R.cR3 = true := run_sp B6_22_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil (-19696)) B6_22_S0.t j4
theorem j3_ok : run lfOK j3 B6_22_R.cL2 = true := run_sp B6_22_S0.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 189643) j3 B6_22_S7.t
theorem j2_ok : run lfOK j2 B6_22_R.cL1 = true := run_sp j3_ok B6_22_S7.ok
def j1 : Tree Lf := .sp 2 (mil (-50)) j2 B6_22_S8.t
theorem j1_ok : run lfOK j1 B6_22_R.k0 = true := run_sp j2_ok B6_22_S8.ok

theorem rect : DHK4.Rect (1 / 2 + (36000 : ℕ) / 1000000) (1 / 2 + (43000 : ℕ) / 1000000) ((600000 : ℕ) / 1000000) ((606000 : ℕ) / 1000000) :=
  tile_sound B6_22_R.r0 j1 B6_22_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_22
