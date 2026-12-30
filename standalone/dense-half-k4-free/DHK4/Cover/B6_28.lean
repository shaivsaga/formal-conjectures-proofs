module

public import DHK4.Cover.B6_28_R
public import DHK4.Cover.B6_28_S0
public import DHK4.Cover.B6_28_S1
public import DHK4.Cover.B6_28_S2
public import DHK4.Cover.B6_28_S3
public import DHK4.Cover.B6_28_S4
public import DHK4.Cover.B6_28_S5
public import DHK4.Cover.B6_28_S6
public import DHK4.Cover.B6_28_S7
public import DHK4.Cover.B6_28_S8
public import DHK4.Cover.B6_28_S9
public import DHK4.Cover.B6_28_S10
public import DHK4.Cover.B6_28_S11
public import DHK4.Cover.B6_28_S12
public import DHK4.Cover.B6_28_S13
public import DHK4.Cover.B6_28_S14
public import DHK4.Cover.B6_28_S15
public import DHK4.Cover.B6_28_S16
public import DHK4.Cover.B6_28_S17

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_28

def j11 : Tree Lf := .sp 1 (mil 55000) B6_28_S4.t B6_28_S5.t
theorem j11_ok : run lfOK j11 B6_28_R.cL10 = true := run_sp B6_28_S4.ok B6_28_S5.ok
def j10 : Tree Lf := .sp 2 (mil (-340)) j11 B6_28_S6.t
theorem j10_ok : run lfOK j10 B6_28_R.cR9 = true := run_sp j11_ok B6_28_S6.ok
def j9 : Tree Lf := .sp 3 (mil 165937) B6_28_S3.t j10
theorem j9_ok : run lfOK j9 B6_28_R.cL8 = true := run_sp B6_28_S3.ok j10_ok
def j8 : Tree Lf := .sp 1 (mil 60000) j9 B6_28_S7.t
theorem j8_ok : run lfOK j8 B6_28_R.cL7 = true := run_sp j9_ok B6_28_S7.ok
def j7 : Tree Lf := .sp 2 (mil 1954) j8 B6_28_S8.t
theorem j7_ok : run lfOK j7 B6_28_R.cR6 = true := run_sp j8_ok B6_28_S8.ok
def j6 : Tree Lf := .sp 3 (mil 142232) B6_28_S2.t j7
theorem j6_ok : run lfOK j6 B6_28_R.cL5 = true := run_sp B6_28_S2.ok j7_ok
def j5 : Tree Lf := .sp 2 (mil 6543) j6 B6_28_S9.t
theorem j5_ok : run lfOK j5 B6_28_R.cR4 = true := run_sp j6_ok B6_28_S9.ok
def j4 : Tree Lf := .sp 3 (mil 94821) B6_28_S1.t j5
theorem j4_ok : run lfOK j4 B6_28_R.cL3 = true := run_sp B6_28_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil 15720) j4 B6_28_S10.t
theorem j3_ok : run lfOK j3 B6_28_R.cL2 = true := run_sp j4_ok B6_28_S10.ok
def j17 : Tree Lf := .sp 1 (mil 60000) B6_28_S11.t B6_28_S12.t
theorem j17_ok : run lfOK j17 B6_28_R.cL16 = true := run_sp B6_28_S11.ok B6_28_S12.ok
def j16 : Tree Lf := .sp 2 (mil 1954) j17 B6_28_S13.t
theorem j16_ok : run lfOK j16 B6_28_R.cL15 = true := run_sp j17_ok B6_28_S13.ok
def j15 : Tree Lf := .sp 3 (mil 237053) j16 B6_28_S14.t
theorem j15_ok : run lfOK j15 B6_28_R.cL14 = true := run_sp j16_ok B6_28_S14.ok
def j14 : Tree Lf := .sp 2 (mil 6543) j15 B6_28_S15.t
theorem j14_ok : run lfOK j14 B6_28_R.cL13 = true := run_sp j15_ok B6_28_S15.ok
def j13 : Tree Lf := .sp 3 (mil 284464) j14 B6_28_S16.t
theorem j13_ok : run lfOK j13 B6_28_R.cL12 = true := run_sp j14_ok B6_28_S16.ok
def j12 : Tree Lf := .sp 2 (mil 15720) j13 B6_28_S17.t
theorem j12_ok : run lfOK j12 B6_28_R.cR2 = true := run_sp j13_ok B6_28_S17.ok
def j2 : Tree Lf := .sp 3 (mil 189643) j3 j12
theorem j2_ok : run lfOK j2 B6_28_R.cR1 = true := run_sp j3_ok j12_ok
def j1 : Tree Lf := .sp 2 (mil (-2634)) B6_28_S0.t j2
theorem j1_ok : run lfOK j1 B6_28_R.k0 = true := run_sp B6_28_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (50000 : ℕ) / 1000000) (1 / 2 + (70000 : ℕ) / 1000000) ((600000 : ℕ) / 1000000) ((606000 : ℕ) / 1000000) :=
  tile_sound B6_28_R.r0 j1 B6_28_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_28
