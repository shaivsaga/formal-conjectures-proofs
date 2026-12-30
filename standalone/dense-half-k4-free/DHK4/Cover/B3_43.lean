module

public import DHK4.Cover.B3_43_R
public import DHK4.Cover.B3_43_S0
public import DHK4.Cover.B3_43_S1
public import DHK4.Cover.B3_43_S2
public import DHK4.Cover.B3_43_S3
public import DHK4.Cover.B3_43_S4
public import DHK4.Cover.B3_43_S5
public import DHK4.Cover.B3_43_S6
public import DHK4.Cover.B3_43_S7
public import DHK4.Cover.B3_43_S8
public import DHK4.Cover.B3_43_S9
public import DHK4.Cover.B3_43_S10
public import DHK4.Cover.B3_43_S11
public import DHK4.Cover.B3_43_S12
public import DHK4.Cover.B3_43_S13
public import DHK4.Cover.B3_43_S14
public import DHK4.Cover.B3_43_S15
public import DHK4.Cover.B3_43_S16
public import DHK4.Cover.B3_43_S17
public import DHK4.Cover.B3_43_S18
public import DHK4.Cover.B3_43_S19
public import DHK4.Cover.B3_43_S20
public import DHK4.Cover.B3_43_S21
public import DHK4.Cover.B3_43_S22
public import DHK4.Cover.B3_43_S23
public import DHK4.Cover.B3_43_S24
public import DHK4.Cover.B3_43_S25

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_43

def j13 : Tree Lf := .sp 3 (mil 379302) B3_43_S11.t B3_43_S12.t
theorem j13_ok : run lfOK j13 B3_43_R.cR12 = true := run_sp B3_43_S11.ok B3_43_S12.ok
def j12 : Tree Lf := .sp 2 (mil 36376) B3_43_S10.t j13
theorem j12_ok : run lfOK j12 B3_43_R.cR11 = true := run_sp B3_43_S10.ok j13_ok
def j11 : Tree Lf := .sp 3 (mil 373281) B3_43_S9.t j12
theorem j11_ok : run lfOK j11 B3_43_R.cR10 = true := run_sp B3_43_S9.ok j12_ok
def j10 : Tree Lf := .sp 2 (mil 35428) B3_43_S8.t j11
theorem j10_ok : run lfOK j10 B3_43_R.cR9 = true := run_sp B3_43_S8.ok j11_ok
def j9 : Tree Lf := .sp 3 (mil 361240) B3_43_S7.t j10
theorem j9_ok : run lfOK j9 B3_43_R.cR8 = true := run_sp B3_43_S7.ok j10_ok
def j8 : Tree Lf := .sp 2 (mil 33532) B3_43_S6.t j9
theorem j8_ok : run lfOK j8 B3_43_R.cR7 = true := run_sp B3_43_S6.ok j9_ok
def j7 : Tree Lf := .sp 3 (mil 337157) B3_43_S5.t j8
theorem j7_ok : run lfOK j7 B3_43_R.cR6 = true := run_sp B3_43_S5.ok j8_ok
def j6 : Tree Lf := .sp 2 (mil 29740) B3_43_S4.t j7
theorem j6_ok : run lfOK j6 B3_43_R.cR5 = true := run_sp B3_43_S4.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 288992) B3_43_S3.t j6
theorem j5_ok : run lfOK j5 B3_43_R.cR4 = true := run_sp B3_43_S3.ok j6_ok
def j4 : Tree Lf := .sp 2 (mil 22156) B3_43_S2.t j5
theorem j4_ok : run lfOK j4 B3_43_R.cR3 = true := run_sp B3_43_S2.ok j5_ok
def j3 : Tree Lf := .sp 3 (mil 192661) B3_43_S1.t j4
theorem j3_ok : run lfOK j3 B3_43_R.cR2 = true := run_sp B3_43_S1.ok j4_ok
def j2 : Tree Lf := .sp 2 (mil 6989) B3_43_S0.t j3
theorem j2_ok : run lfOK j2 B3_43_R.cL1 = true := run_sp B3_43_S0.ok j3_ok
def j25 : Tree Lf := .sp 3 (mil 391343) B3_43_S19.t B3_43_S20.t
theorem j25_ok : run lfOK j25 B3_43_R.cR24 = true := run_sp B3_43_S19.ok B3_43_S20.ok
def j24 : Tree Lf := .sp 2 (mil 36376) B3_43_S18.t j25
theorem j24_ok : run lfOK j24 B3_43_R.cL23 = true := run_sp B3_43_S18.ok j25_ok
def j23 : Tree Lf := .sp 3 (mil 397364) j24 B3_43_S21.t
theorem j23_ok : run lfOK j23 B3_43_R.cR22 = true := run_sp j24_ok B3_43_S21.ok
def j22 : Tree Lf := .sp 2 (mil 35428) B3_43_S17.t j23
theorem j22_ok : run lfOK j22 B3_43_R.cL21 = true := run_sp B3_43_S17.ok j23_ok
def j21 : Tree Lf := .sp 3 (mil 409405) j22 B3_43_S22.t
theorem j21_ok : run lfOK j21 B3_43_R.cR20 = true := run_sp j22_ok B3_43_S22.ok
def j20 : Tree Lf := .sp 2 (mil 33532) B3_43_S16.t j21
theorem j20_ok : run lfOK j20 B3_43_R.cL19 = true := run_sp B3_43_S16.ok j21_ok
def j19 : Tree Lf := .sp 3 (mil 433488) j20 B3_43_S23.t
theorem j19_ok : run lfOK j19 B3_43_R.cR18 = true := run_sp j20_ok B3_43_S23.ok
def j18 : Tree Lf := .sp 2 (mil 29740) B3_43_S15.t j19
theorem j18_ok : run lfOK j18 B3_43_R.cL17 = true := run_sp B3_43_S15.ok j19_ok
def j17 : Tree Lf := .sp 3 (mil 481654) j18 B3_43_S24.t
theorem j17_ok : run lfOK j17 B3_43_R.cR16 = true := run_sp j18_ok B3_43_S24.ok
def j16 : Tree Lf := .sp 2 (mil 22156) B3_43_S14.t j17
theorem j16_ok : run lfOK j16 B3_43_R.cL15 = true := run_sp B3_43_S14.ok j17_ok
def j15 : Tree Lf := .sp 3 (mil 577985) j16 B3_43_S25.t
theorem j15_ok : run lfOK j15 B3_43_R.cR14 = true := run_sp j16_ok B3_43_S25.ok
def j14 : Tree Lf := .sp 2 (mil 6989) B3_43_S13.t j15
theorem j14_ok : run lfOK j14 B3_43_R.cR1 = true := run_sp B3_43_S13.ok j15_ok
def j1 : Tree Lf := .sp 3 (mil 385323) j2 j14
theorem j1_ok : run lfOK j1 B3_43_R.k0 = true := run_sp j2_ok j14_ok

theorem rect : DHK4.Rect (1 / 2 + (40000 : ℕ) / 1000000) (1 / 2 + (40625 : ℕ) / 1000000) ((530187 : ℕ) / 1000000) ((530625 : ℕ) / 1000000) :=
  tile_sound B3_43_R.r0 j1 B3_43_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_43
