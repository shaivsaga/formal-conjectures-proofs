module

public import DHK4.Cover.B5_43_R
public import DHK4.Cover.B5_43_S0
public import DHK4.Cover.B5_43_S1
public import DHK4.Cover.B5_43_S2
public import DHK4.Cover.B5_43_S3
public import DHK4.Cover.B5_43_S4
public import DHK4.Cover.B5_43_S5
public import DHK4.Cover.B5_43_S6
public import DHK4.Cover.B5_43_S7
public import DHK4.Cover.B5_43_S8
public import DHK4.Cover.B5_43_S9
public import DHK4.Cover.B5_43_S10
public import DHK4.Cover.B5_43_S11
public import DHK4.Cover.B5_43_S12
public import DHK4.Cover.B5_43_S13
public import DHK4.Cover.B5_43_S14
public import DHK4.Cover.B5_43_S15
public import DHK4.Cover.B5_43_S16
public import DHK4.Cover.B5_43_S17
public import DHK4.Cover.B5_43_S18
public import DHK4.Cover.B5_43_S19
public import DHK4.Cover.B5_43_S20
public import DHK4.Cover.B5_43_S21
public import DHK4.Cover.B5_43_S22
public import DHK4.Cover.B5_43_S23
public import DHK4.Cover.B5_43_S24

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_43

def j8 : Tree Lf := .sp 3 (mil 226046) B5_43_S5.t B5_43_S6.t
theorem j8_ok : run lfOK j8 B5_43_R.cL7 = true := run_sp B5_43_S5.ok B5_43_S6.ok
def j11 : Tree Lf := .sp 3 (mil 242192) B5_43_S9.t B5_43_S10.t
theorem j11_ok : run lfOK j11 B5_43_R.cR10 = true := run_sp B5_43_S9.ok B5_43_S10.ok
def j10 : Tree Lf := .sp 2 (mil 41948) B5_43_S8.t j11
theorem j10_ok : run lfOK j10 B5_43_R.cR9 = true := run_sp B5_43_S8.ok j11_ok
def j9 : Tree Lf := .sp 3 (mil 226046) B5_43_S7.t j10
theorem j9_ok : run lfOK j9 B5_43_R.cR7 = true := run_sp B5_43_S7.ok j10_ok
def j7 : Tree Lf := .sp 2 (mil 39642) j8 j9
theorem j7_ok : run lfOK j7 B5_43_R.cR6 = true := run_sp j8_ok j9_ok
def j6 : Tree Lf := .sp 3 (mil 193754) B5_43_S4.t j7
theorem j6_ok : run lfOK j6 B5_43_R.cR5 = true := run_sp B5_43_S4.ok j7_ok
def j5 : Tree Lf := .sp 2 (mil 35030) B5_43_S3.t j6
theorem j5_ok : run lfOK j5 B5_43_R.cR4 = true := run_sp B5_43_S3.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 129169) B5_43_S2.t j5
theorem j4_ok : run lfOK j4 B5_43_R.cR3 = true := run_sp B5_43_S2.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil 25805) B5_43_S1.t j4
theorem j3_ok : run lfOK j3 B5_43_R.cL2 = true := run_sp B5_43_S1.ok j4_ok
def j22 : Tree Lf := .sp 2 (mil 43101) B5_43_S15.t B5_43_S16.t
theorem j22_ok : run lfOK j22 B5_43_R.cL21 = true := run_sp B5_43_S15.ok B5_43_S16.ok
def j21 : Tree Lf := .sp 0 (mil 558000) j22 B5_43_S17.t
theorem j21_ok : run lfOK j21 B5_43_R.cL20 = true := run_sp j22_ok B5_43_S17.ok
def j20 : Tree Lf := .sp 1 (mil 27000) j21 B5_43_S18.t
theorem j20_ok : run lfOK j20 B5_43_R.cL19 = true := run_sp j21_ok B5_43_S18.ok
def j19 : Tree Lf := .sp 3 (mil 274485) j20 B5_43_S19.t
theorem j19_ok : run lfOK j19 B5_43_R.cR18 = true := run_sp j20_ok B5_43_S19.ok
def j18 : Tree Lf := .sp 2 (mil 41948) B5_43_S14.t j19
theorem j18_ok : run lfOK j18 B5_43_R.cL17 = true := run_sp B5_43_S14.ok j19_ok
def j24 : Tree Lf := .sp 3 (mil 306777) B5_43_S21.t B5_43_S22.t
theorem j24_ok : run lfOK j24 B5_43_R.cR23 = true := run_sp B5_43_S21.ok B5_43_S22.ok
def j23 : Tree Lf := .sp 2 (mil 41948) B5_43_S20.t j24
theorem j23_ok : run lfOK j23 B5_43_R.cR17 = true := run_sp B5_43_S20.ok j24_ok
def j17 : Tree Lf := .sp 3 (mil 290631) j18 j23
theorem j17_ok : run lfOK j17 B5_43_R.cR16 = true := run_sp j18_ok j23_ok
def j16 : Tree Lf := .sp 2 (mil 39642) B5_43_S13.t j17
theorem j16_ok : run lfOK j16 B5_43_R.cL15 = true := run_sp B5_43_S13.ok j17_ok
def j15 : Tree Lf := .sp 3 (mil 322923) j16 B5_43_S23.t
theorem j15_ok : run lfOK j15 B5_43_R.cR14 = true := run_sp j16_ok B5_43_S23.ok
def j14 : Tree Lf := .sp 2 (mil 35030) B5_43_S12.t j15
theorem j14_ok : run lfOK j14 B5_43_R.cL13 = true := run_sp B5_43_S12.ok j15_ok
def j13 : Tree Lf := .sp 3 (mil 387508) j14 B5_43_S24.t
theorem j13_ok : run lfOK j13 B5_43_R.cR12 = true := run_sp j14_ok B5_43_S24.ok
def j12 : Tree Lf := .sp 2 (mil 25805) B5_43_S11.t j13
theorem j12_ok : run lfOK j12 B5_43_R.cR2 = true := run_sp B5_43_S11.ok j13_ok
def j2 : Tree Lf := .sp 3 (mil 258339) j3 j12
theorem j2_ok : run lfOK j2 B5_43_R.cR1 = true := run_sp j3_ok j12_ok
def j1 : Tree Lf := .sp 2 (mil 7355) B5_43_S0.t j2
theorem j1_ok : run lfOK j1 B5_43_R.k0 = true := run_sp B5_43_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (24000 : ℕ) / 1000000) (1 / 2 + (30000 : ℕ) / 1000000) ((554000 : ℕ) / 1000000) ((562000 : ℕ) / 1000000) :=
  tile_sound B5_43_R.r0 j1 B5_43_R.root_ok j1_ok

end DHK4.Cover.Cov.B5_43
