module

public import DHK4.Cover.B3_45_R
public import DHK4.Cover.B3_45_S0
public import DHK4.Cover.B3_45_S1
public import DHK4.Cover.B3_45_S2
public import DHK4.Cover.B3_45_S3
public import DHK4.Cover.B3_45_S4
public import DHK4.Cover.B3_45_S5
public import DHK4.Cover.B3_45_S6
public import DHK4.Cover.B3_45_S7
public import DHK4.Cover.B3_45_S8
public import DHK4.Cover.B3_45_S9
public import DHK4.Cover.B3_45_S10
public import DHK4.Cover.B3_45_S11
public import DHK4.Cover.B3_45_S12
public import DHK4.Cover.B3_45_S13
public import DHK4.Cover.B3_45_S14
public import DHK4.Cover.B3_45_S15
public import DHK4.Cover.B3_45_S16
public import DHK4.Cover.B3_45_S17
public import DHK4.Cover.B3_45_S18
public import DHK4.Cover.B3_45_S19
public import DHK4.Cover.B3_45_S20
public import DHK4.Cover.B3_45_S21
public import DHK4.Cover.B3_45_S22

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_45

def j14 : Tree Lf := .sp 3 (mil 417718) B3_45_S8.t B3_45_S9.t
theorem j14_ok : run lfOK j14 B3_45_R.cR13 = true := run_sp B3_45_S8.ok B3_45_S9.ok
def j13 : Tree Lf := .sp 2 (mil 31245) B3_45_S7.t j14
theorem j13_ok : run lfOK j13 B3_45_R.cR12 = true := run_sp B3_45_S7.ok j14_ok
def j12 : Tree Lf := .sp 3 (mil 414530) B3_45_S6.t j13
theorem j12_ok : run lfOK j12 B3_45_R.cR11 = true := run_sp B3_45_S6.ok j13_ok
def j11 : Tree Lf := .sp 2 (mil 30385) B3_45_S5.t j12
theorem j11_ok : run lfOK j11 B3_45_R.cL10 = true := run_sp B3_45_S5.ok j12_ok
def j21 : Tree Lf := .sp 3 (mil 422501) B3_45_S13.t B3_45_S14.t
theorem j21_ok : run lfOK j21 B3_45_R.cL20 = true := run_sp B3_45_S13.ok B3_45_S14.ok
def j20 : Tree Lf := .sp 1 (mil 53125) j21 B3_45_S15.t
theorem j20_ok : run lfOK j20 B3_45_R.cR19 = true := run_sp j21_ok B3_45_S15.ok
def j19 : Tree Lf := .sp 2 (mil 31675) B3_45_S12.t j20
theorem j19_ok : run lfOK j19 B3_45_R.cL18 = true := run_sp B3_45_S12.ok j20_ok
def j22 : Tree Lf := .sp 2 (mil 31675) B3_45_S16.t B3_45_S17.t
theorem j22_ok : run lfOK j22 B3_45_R.cR18 = true := run_sp B3_45_S16.ok B3_45_S17.ok
def j18 : Tree Lf := .sp 3 (mil 424095) j19 j22
theorem j18_ok : run lfOK j18 B3_45_R.cR17 = true := run_sp j19_ok j22_ok
def j17 : Tree Lf := .sp 2 (mil 31245) B3_45_S11.t j18
theorem j17_ok : run lfOK j17 B3_45_R.cL16 = true := run_sp B3_45_S11.ok j18_ok
def j16 : Tree Lf := .sp 3 (mil 427284) j17 B3_45_S18.t
theorem j16_ok : run lfOK j16 B3_45_R.cR15 = true := run_sp j17_ok B3_45_S18.ok
def j15 : Tree Lf := .sp 2 (mil 30385) B3_45_S10.t j16
theorem j15_ok : run lfOK j15 B3_45_R.cR10 = true := run_sp B3_45_S10.ok j16_ok
def j10 : Tree Lf := .sp 3 (mil 420907) j11 j15
theorem j10_ok : run lfOK j10 B3_45_R.cR9 = true := run_sp j11_ok j15_ok
def j9 : Tree Lf := .sp 2 (mil 28665) B3_45_S4.t j10
theorem j9_ok : run lfOK j9 B3_45_R.cL8 = true := run_sp B3_45_S4.ok j10_ok
def j8 : Tree Lf := .sp 3 (mil 433662) j9 B3_45_S19.t
theorem j8_ok : run lfOK j8 B3_45_R.cR7 = true := run_sp j9_ok B3_45_S19.ok
def j7 : Tree Lf := .sp 2 (mil 25225) B3_45_S3.t j8
theorem j7_ok : run lfOK j7 B3_45_R.cL6 = true := run_sp B3_45_S3.ok j8_ok
def j6 : Tree Lf := .sp 3 (mil 459172) j7 B3_45_S20.t
theorem j6_ok : run lfOK j6 B3_45_R.cR5 = true := run_sp j7_ok B3_45_S20.ok
def j5 : Tree Lf := .sp 2 (mil 18345) B3_45_S2.t j6
theorem j5_ok : run lfOK j5 B3_45_R.cL4 = true := run_sp B3_45_S2.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 510191) j5 B3_45_S21.t
theorem j4_ok : run lfOK j4 B3_45_R.cR3 = true := run_sp j5_ok B3_45_S21.ok
def j3 : Tree Lf := .sp 2 (mil 4584) B3_45_S1.t j4
theorem j3_ok : run lfOK j3 B3_45_R.cL2 = true := run_sp B3_45_S1.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 612230) j3 B3_45_S22.t
theorem j2_ok : run lfOK j2 B3_45_R.cR1 = true := run_sp j3_ok B3_45_S22.ok
def j1 : Tree Lf := .sp 3 (mil 408153) B3_45_S0.t j2
theorem j1_ok : run lfOK j1 B3_45_R.k0 = true := run_sp B3_45_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (52500 : ℕ) / 1000000) (1 / 2 + (53750 : ℕ) / 1000000) ((528000 : ℕ) / 1000000) ((528437 : ℕ) / 1000000) :=
  tile_sound B3_45_R.r0 j1 B3_45_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_45
