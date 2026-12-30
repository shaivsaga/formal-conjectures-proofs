module

public import DHK4.Cover.B6_21_R
public import DHK4.Cover.B6_21_S0
public import DHK4.Cover.B6_21_S1
public import DHK4.Cover.B6_21_S2
public import DHK4.Cover.B6_21_S3
public import DHK4.Cover.B6_21_S4
public import DHK4.Cover.B6_21_S5
public import DHK4.Cover.B6_21_S6
public import DHK4.Cover.B6_21_S7
public import DHK4.Cover.B6_21_S8
public import DHK4.Cover.B6_21_S9
public import DHK4.Cover.B6_21_S10
public import DHK4.Cover.B6_21_S11
public import DHK4.Cover.B6_21_S12
public import DHK4.Cover.B6_21_S13

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_21

def j8 : Tree Lf := .sp 3 (mil 162372) B6_21_S5.t B6_21_S6.t
theorem j8_ok : run lfOK j8 B6_21_R.cR7 = true := run_sp B6_21_S5.ok B6_21_S6.ok
def j7 : Tree Lf := .sp 2 (mil (-5802)) B6_21_S4.t j8
theorem j7_ok : run lfOK j7 B6_21_R.cR6 = true := run_sp B6_21_S4.ok j8_ok
def j6 : Tree Lf := .sp 3 (mil 139176) B6_21_S3.t j7
theorem j6_ok : run lfOK j6 B6_21_R.cR5 = true := run_sp B6_21_S3.ok j7_ok
def j5 : Tree Lf := .sp 2 (mil (-10798)) B6_21_S2.t j6
theorem j5_ok : run lfOK j5 B6_21_R.cR4 = true := run_sp B6_21_S2.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 92784) B6_21_S1.t j5
theorem j4_ok : run lfOK j4 B6_21_R.cR3 = true := run_sp B6_21_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil (-20791)) B6_21_S0.t j4
theorem j3_ok : run lfOK j3 B6_21_R.cL2 = true := run_sp B6_21_S0.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 185569) j3 B6_21_S7.t
theorem j2_ok : run lfOK j2 B6_21_R.cL1 = true := run_sp j3_ok B6_21_S7.ok
def j13 : Tree Lf := .sp 3 (mil 231961) B6_21_S11.t B6_21_S12.t
theorem j13_ok : run lfOK j13 B6_21_R.cR12 = true := run_sp B6_21_S11.ok B6_21_S12.ok
def j12 : Tree Lf := .sp 2 (mil 29174) B6_21_S10.t j13
theorem j12_ok : run lfOK j12 B6_21_R.cL11 = true := run_sp B6_21_S10.ok j13_ok
def j11 : Tree Lf := .sp 3 (mil 278353) j12 B6_21_S13.t
theorem j11_ok : run lfOK j11 B6_21_R.cR10 = true := run_sp j12_ok B6_21_S13.ok
def j10 : Tree Lf := .sp 2 (mil 19181) B6_21_S9.t j11
theorem j10_ok : run lfOK j10 B6_21_R.cR9 = true := run_sp B6_21_S9.ok j11_ok
def j9 : Tree Lf := .sp 3 (mil 185569) B6_21_S8.t j10
theorem j9_ok : run lfOK j9 B6_21_R.cR1 = true := run_sp B6_21_S8.ok j10_ok
def j1 : Tree Lf := .sp 2 (mil (-805)) j2 j9
theorem j1_ok : run lfOK j1 B6_21_R.k0 = true := run_sp j2_ok j9_ok

theorem rect : DHK4.Rect (1 / 2 + (36000 : ℕ) / 1000000) (1 / 2 + (43000 : ℕ) / 1000000) ((606000 : ℕ) / 1000000) ((612000 : ℕ) / 1000000) :=
  tile_sound B6_21_R.r0 j1 B6_21_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_21
