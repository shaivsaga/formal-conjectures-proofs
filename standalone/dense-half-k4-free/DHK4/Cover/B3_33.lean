module

public import DHK4.Cover.B3_33_R
public import DHK4.Cover.B3_33_S0
public import DHK4.Cover.B3_33_S1
public import DHK4.Cover.B3_33_S2
public import DHK4.Cover.B3_33_S3
public import DHK4.Cover.B3_33_S4
public import DHK4.Cover.B3_33_S5
public import DHK4.Cover.B3_33_S6
public import DHK4.Cover.B3_33_S7
public import DHK4.Cover.B3_33_S8
public import DHK4.Cover.B3_33_S9
public import DHK4.Cover.B3_33_S10
public import DHK4.Cover.B3_33_S11

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_33

def j11 : Tree Lf := .sp 3 (mil 415909) B3_33_S6.t B3_33_S7.t
theorem j11_ok : run lfOK j11 B3_33_R.cR10 = true := run_sp B3_33_S6.ok B3_33_S7.ok
def j10 : Tree Lf := .sp 2 (mil 30378) B3_33_S5.t j11
theorem j10_ok : run lfOK j10 B3_33_R.cL9 = true := run_sp B3_33_S5.ok j11_ok
def j9 : Tree Lf := .sp 3 (mil 428512) j10 B3_33_S8.t
theorem j9_ok : run lfOK j9 B3_33_R.cR8 = true := run_sp j10_ok B3_33_S8.ok
def j8 : Tree Lf := .sp 2 (mil 28655) B3_33_S4.t j9
theorem j8_ok : run lfOK j8 B3_33_R.cL7 = true := run_sp B3_33_S4.ok j9_ok
def j7 : Tree Lf := .sp 3 (mil 453719) j8 B3_33_S9.t
theorem j7_ok : run lfOK j7 B3_33_R.cR6 = true := run_sp j8_ok B3_33_S9.ok
def j6 : Tree Lf := .sp 2 (mil 25210) B3_33_S3.t j7
theorem j6_ok : run lfOK j6 B3_33_R.cL5 = true := run_sp B3_33_S3.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 504132) j6 B3_33_S10.t
theorem j5_ok : run lfOK j5 B3_33_R.cR4 = true := run_sp j6_ok B3_33_S10.ok
def j4 : Tree Lf := .sp 2 (mil 18320) B3_33_S2.t j5
theorem j4_ok : run lfOK j4 B3_33_R.cL3 = true := run_sp B3_33_S2.ok j5_ok
def j3 : Tree Lf := .sp 3 (mil 604959) j4 B3_33_S11.t
theorem j3_ok : run lfOK j3 B3_33_R.cR2 = true := run_sp j4_ok B3_33_S11.ok
def j2 : Tree Lf := .sp 2 (mil 4540) B3_33_S1.t j3
theorem j2_ok : run lfOK j2 B3_33_R.cR1 = true := run_sp B3_33_S1.ok j3_ok
def j1 : Tree Lf := .sp 3 (mil 403306) B3_33_S0.t j2
theorem j1_ok : run lfOK j1 B3_33_R.k0 = true := run_sp B3_33_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (52500 : ℕ) / 1000000) (1 / 2 + (53750 : ℕ) / 1000000) ((528437 : ℕ) / 1000000) ((528875 : ℕ) / 1000000) :=
  tile_sound B3_33_R.r0 j1 B3_33_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_33
