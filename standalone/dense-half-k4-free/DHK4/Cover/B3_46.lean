module

public import DHK4.Cover.B3_46_R
public import DHK4.Cover.B3_46_S0
public import DHK4.Cover.B3_46_S1
public import DHK4.Cover.B3_46_S2
public import DHK4.Cover.B3_46_S3
public import DHK4.Cover.B3_46_S4
public import DHK4.Cover.B3_46_S5
public import DHK4.Cover.B3_46_S6
public import DHK4.Cover.B3_46_S7
public import DHK4.Cover.B3_46_S8
public import DHK4.Cover.B3_46_S9
public import DHK4.Cover.B3_46_S10
public import DHK4.Cover.B3_46_S11
public import DHK4.Cover.B3_46_S12
public import DHK4.Cover.B3_46_S13
public import DHK4.Cover.B3_46_S14
public import DHK4.Cover.B3_46_S15
public import DHK4.Cover.B3_46_S16
public import DHK4.Cover.B3_46_S17
public import DHK4.Cover.B3_46_S18
public import DHK4.Cover.B3_46_S19
public import DHK4.Cover.B3_46_S20
public import DHK4.Cover.B3_46_S21
public import DHK4.Cover.B3_46_S22
public import DHK4.Cover.B3_46_S23
public import DHK4.Cover.B3_46_S24
public import DHK4.Cover.B3_46_S25
public import DHK4.Cover.B3_46_S26
public import DHK4.Cover.B3_46_S27
public import DHK4.Cover.B3_46_S28
public import DHK4.Cover.B3_46_S29
public import DHK4.Cover.B3_46_S30

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_46

def j12 : Tree Lf := .sp 2 (mil 32242) B3_46_S10.t B3_46_S11.t
theorem j12_ok : run lfOK j12 B3_46_R.cR11 = true := run_sp B3_46_S10.ok B3_46_S11.ok
def j11 : Tree Lf := .sp 3 (mil 395398) B3_46_S9.t j12
theorem j11_ok : run lfOK j11 B3_46_R.cR10 = true := run_sp B3_46_S9.ok j12_ok
def j10 : Tree Lf := .sp 2 (mil 31362) B3_46_S8.t j11
theorem j10_ok : run lfOK j10 B3_46_R.cR9 = true := run_sp B3_46_S8.ok j11_ok
def j9 : Tree Lf := .sp 3 (mil 382643) B3_46_S7.t j10
theorem j9_ok : run lfOK j9 B3_46_R.cR8 = true := run_sp B3_46_S7.ok j10_ok
def j8 : Tree Lf := .sp 2 (mil 29603) B3_46_S6.t j9
theorem j8_ok : run lfOK j8 B3_46_R.cR7 = true := run_sp B3_46_S6.ok j9_ok
def j7 : Tree Lf := .sp 3 (mil 357133) B3_46_S5.t j8
theorem j7_ok : run lfOK j7 B3_46_R.cR6 = true := run_sp B3_46_S5.ok j8_ok
def j6 : Tree Lf := .sp 2 (mil 26084) B3_46_S4.t j7
theorem j6_ok : run lfOK j6 B3_46_R.cR5 = true := run_sp B3_46_S4.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 306114) B3_46_S3.t j6
theorem j5_ok : run lfOK j5 B3_46_R.cR4 = true := run_sp B3_46_S3.ok j6_ok
def j4 : Tree Lf := .sp 2 (mil 19046) B3_46_S2.t j5
theorem j4_ok : run lfOK j4 B3_46_R.cR3 = true := run_sp B3_46_S2.ok j5_ok
def j3 : Tree Lf := .sp 3 (mil 204076) B3_46_S1.t j4
theorem j3_ok : run lfOK j3 B3_46_R.cR2 = true := run_sp B3_46_S1.ok j4_ok
def j2 : Tree Lf := .sp 2 (mil 4970) B3_46_S0.t j3
theorem j2_ok : run lfOK j2 B3_46_R.cL1 = true := run_sp B3_46_S0.ok j3_ok
def j25 : Tree Lf := .sp 1 (mil 51250) B3_46_S18.t B3_46_S19.t
theorem j25_ok : run lfOK j25 B3_46_R.cL24 = true := run_sp B3_46_S18.ok B3_46_S19.ok
def j27 : Tree Lf := .sp 2 (mil 32682) B3_46_S20.t B3_46_S21.t
theorem j27_ok : run lfOK j27 B3_46_R.cL26 = true := run_sp B3_46_S20.ok B3_46_S21.ok
def j26 : Tree Lf := .sp 1 (mil 51250) j27 B3_46_S22.t
theorem j26_ok : run lfOK j26 B3_46_R.cR24 = true := run_sp j27_ok B3_46_S22.ok
def j24 : Tree Lf := .sp 3 (mil 414530) j25 j26
theorem j24_ok : run lfOK j24 B3_46_R.cR23 = true := run_sp j25_ok j26_ok
def j23 : Tree Lf := .sp 2 (mil 32242) B3_46_S17.t j24
theorem j23_ok : run lfOK j23 B3_46_R.cL22 = true := run_sp B3_46_S17.ok j24_ok
def j30 : Tree Lf := .sp 1 (mil 51250) B3_46_S24.t B3_46_S25.t
theorem j30_ok : run lfOK j30 B3_46_R.cL29 = true := run_sp B3_46_S24.ok B3_46_S25.ok
def j29 : Tree Lf := .sp 3 (mil 427284) j30 B3_46_S26.t
theorem j29_ok : run lfOK j29 B3_46_R.cR28 = true := run_sp j30_ok B3_46_S26.ok
def j28 : Tree Lf := .sp 2 (mil 32242) B3_46_S23.t j29
theorem j28_ok : run lfOK j28 B3_46_R.cR22 = true := run_sp B3_46_S23.ok j29_ok
def j22 : Tree Lf := .sp 3 (mil 420907) j23 j28
theorem j22_ok : run lfOK j22 B3_46_R.cR21 = true := run_sp j23_ok j28_ok
def j21 : Tree Lf := .sp 2 (mil 31362) B3_46_S16.t j22
theorem j21_ok : run lfOK j21 B3_46_R.cL20 = true := run_sp B3_46_S16.ok j22_ok
def j20 : Tree Lf := .sp 3 (mil 433662) j21 B3_46_S27.t
theorem j20_ok : run lfOK j20 B3_46_R.cR19 = true := run_sp j21_ok B3_46_S27.ok
def j19 : Tree Lf := .sp 2 (mil 29603) B3_46_S15.t j20
theorem j19_ok : run lfOK j19 B3_46_R.cL18 = true := run_sp B3_46_S15.ok j20_ok
def j18 : Tree Lf := .sp 3 (mil 459172) j19 B3_46_S28.t
theorem j18_ok : run lfOK j18 B3_46_R.cR17 = true := run_sp j19_ok B3_46_S28.ok
def j17 : Tree Lf := .sp 2 (mil 26084) B3_46_S14.t j18
theorem j17_ok : run lfOK j17 B3_46_R.cL16 = true := run_sp B3_46_S14.ok j18_ok
def j16 : Tree Lf := .sp 3 (mil 510191) j17 B3_46_S29.t
theorem j16_ok : run lfOK j16 B3_46_R.cR15 = true := run_sp j17_ok B3_46_S29.ok
def j15 : Tree Lf := .sp 2 (mil 19046) B3_46_S13.t j16
theorem j15_ok : run lfOK j15 B3_46_R.cL14 = true := run_sp B3_46_S13.ok j16_ok
def j14 : Tree Lf := .sp 3 (mil 612230) j15 B3_46_S30.t
theorem j14_ok : run lfOK j14 B3_46_R.cR13 = true := run_sp j15_ok B3_46_S30.ok
def j13 : Tree Lf := .sp 2 (mil 4970) B3_46_S12.t j14
theorem j13_ok : run lfOK j13 B3_46_R.cR1 = true := run_sp B3_46_S12.ok j14_ok
def j1 : Tree Lf := .sp 3 (mil 408153) j2 j13
theorem j1_ok : run lfOK j1 B3_46_R.k0 = true := run_sp j2_ok j13_ok

theorem rect : DHK4.Rect (1 / 2 + (50000 : ℕ) / 1000000) (1 / 2 + (52500 : ℕ) / 1000000) ((528000 : ℕ) / 1000000) ((529750 : ℕ) / 1000000) :=
  tile_sound B3_46_R.r0 j1 B3_46_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_46
