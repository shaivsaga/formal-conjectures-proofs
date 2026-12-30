module

public import DHK4.Cover.B3_35_R
public import DHK4.Cover.B3_35_S0
public import DHK4.Cover.B3_35_S1
public import DHK4.Cover.B3_35_S2
public import DHK4.Cover.B3_35_S3
public import DHK4.Cover.B3_35_S4
public import DHK4.Cover.B3_35_S5
public import DHK4.Cover.B3_35_S6
public import DHK4.Cover.B3_35_S7
public import DHK4.Cover.B3_35_S8
public import DHK4.Cover.B3_35_S9
public import DHK4.Cover.B3_35_S10
public import DHK4.Cover.B3_35_S11

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_35

def j11 : Tree Lf := .sp 3 (mil 390702) B3_35_S9.t B3_35_S10.t
theorem j11_ok : run lfOK j11 B3_35_R.cR10 = true := run_sp B3_35_S9.ok B3_35_S10.ok
def j10 : Tree Lf := .sp 2 (mil 34763) B3_35_S8.t j11
theorem j10_ok : run lfOK j10 B3_35_R.cR9 = true := run_sp B3_35_S8.ok j11_ok
def j9 : Tree Lf := .sp 3 (mil 378099) B3_35_S7.t j10
theorem j9_ok : run lfOK j9 B3_35_R.cR8 = true := run_sp B3_35_S7.ok j10_ok
def j8 : Tree Lf := .sp 2 (mil 32899) B3_35_S6.t j9
theorem j8_ok : run lfOK j8 B3_35_R.cR7 = true := run_sp B3_35_S6.ok j9_ok
def j7 : Tree Lf := .sp 3 (mil 352892) B3_35_S5.t j8
theorem j7_ok : run lfOK j7 B3_35_R.cR6 = true := run_sp B3_35_S5.ok j8_ok
def j6 : Tree Lf := .sp 2 (mil 29171) B3_35_S4.t j7
theorem j6_ok : run lfOK j6 B3_35_R.cR5 = true := run_sp B3_35_S4.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 302479) B3_35_S3.t j6
theorem j5_ok : run lfOK j5 B3_35_R.cR4 = true := run_sp B3_35_S3.ok j6_ok
def j4 : Tree Lf := .sp 2 (mil 21715) B3_35_S2.t j5
theorem j4_ok : run lfOK j4 B3_35_R.cR3 = true := run_sp B3_35_S2.ok j5_ok
def j3 : Tree Lf := .sp 3 (mil 201653) B3_35_S1.t j4
theorem j3_ok : run lfOK j3 B3_35_R.cR2 = true := run_sp B3_35_S1.ok j4_ok
def j2 : Tree Lf := .sp 2 (mil 6803) B3_35_S0.t j3
theorem j2_ok : run lfOK j2 B3_35_R.cL1 = true := run_sp B3_35_S0.ok j3_ok
def j1 : Tree Lf := .sp 3 (mil 403306) j2 B3_35_S11.t
theorem j1_ok : run lfOK j1 B3_35_R.k0 = true := run_sp j2_ok B3_35_S11.ok

theorem rect : DHK4.Rect (1 / 2 + (41875 : ℕ) / 1000000) (1 / 2 + (42500 : ℕ) / 1000000) ((528437 : ℕ) / 1000000) ((528875 : ℕ) / 1000000) :=
  tile_sound B3_35_R.r0 j1 B3_35_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_35
