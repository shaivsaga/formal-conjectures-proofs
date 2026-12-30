module

public import DHK4.Cover.B3_47_R
public import DHK4.Cover.B3_47_S0
public import DHK4.Cover.B3_47_S1
public import DHK4.Cover.B3_47_S2
public import DHK4.Cover.B3_47_S3
public import DHK4.Cover.B3_47_S4
public import DHK4.Cover.B3_47_S5
public import DHK4.Cover.B3_47_S6
public import DHK4.Cover.B3_47_S7
public import DHK4.Cover.B3_47_S8
public import DHK4.Cover.B3_47_S9
public import DHK4.Cover.B3_47_S10
public import DHK4.Cover.B3_47_S11
public import DHK4.Cover.B3_47_S12
public import DHK4.Cover.B3_47_S13
public import DHK4.Cover.B3_47_S14
public import DHK4.Cover.B3_47_S15
public import DHK4.Cover.B3_47_S16
public import DHK4.Cover.B3_47_S17
public import DHK4.Cover.B3_47_S18
public import DHK4.Cover.B3_47_S19
public import DHK4.Cover.B3_47_S20
public import DHK4.Cover.B3_47_S21
public import DHK4.Cover.B3_47_S22
public import DHK4.Cover.B3_47_S23
public import DHK4.Cover.B3_47_S24
public import DHK4.Cover.B3_47_S25
public import DHK4.Cover.B3_47_S26

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_47

def j11 : Tree Lf := .sp 3 (mil 395398) B3_47_S8.t B3_47_S9.t
theorem j11_ok : run lfOK j11 B3_47_R.cL10 = true := run_sp B3_47_S8.ok B3_47_S9.ok
def j12 : Tree Lf := .sp 3 (mil 395398) B3_47_S10.t B3_47_S11.t
theorem j12_ok : run lfOK j12 B3_47_R.cR10 = true := run_sp B3_47_S10.ok B3_47_S11.ok
def j10 : Tree Lf := .sp 2 (mil 33744) j11 j12
theorem j10_ok : run lfOK j10 B3_47_R.cR9 = true := run_sp j11_ok j12_ok
def j9 : Tree Lf := .sp 3 (mil 382643) B3_47_S7.t j10
theorem j9_ok : run lfOK j9 B3_47_R.cR8 = true := run_sp B3_47_S7.ok j10_ok
def j8 : Tree Lf := .sp 2 (mil 31897) B3_47_S6.t j9
theorem j8_ok : run lfOK j8 B3_47_R.cR7 = true := run_sp B3_47_S6.ok j9_ok
def j7 : Tree Lf := .sp 3 (mil 357133) B3_47_S5.t j8
theorem j7_ok : run lfOK j7 B3_47_R.cR6 = true := run_sp B3_47_S5.ok j8_ok
def j6 : Tree Lf := .sp 2 (mil 28203) B3_47_S4.t j7
theorem j6_ok : run lfOK j6 B3_47_R.cR5 = true := run_sp B3_47_S4.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 306114) B3_47_S3.t j6
theorem j5_ok : run lfOK j5 B3_47_R.cR4 = true := run_sp B3_47_S3.ok j6_ok
def j4 : Tree Lf := .sp 2 (mil 20815) B3_47_S2.t j5
theorem j4_ok : run lfOK j4 B3_47_R.cR3 = true := run_sp B3_47_S2.ok j5_ok
def j3 : Tree Lf := .sp 3 (mil 204076) B3_47_S1.t j4
theorem j3_ok : run lfOK j3 B3_47_R.cR2 = true := run_sp B3_47_S1.ok j4_ok
def j2 : Tree Lf := .sp 2 (mil 6040) B3_47_S0.t j3
theorem j2_ok : run lfOK j2 B3_47_R.cL1 = true := run_sp B3_47_S0.ok j3_ok
def j25 : Tree Lf := .sp 3 (mil 414530) B3_47_S18.t B3_47_S19.t
theorem j25_ok : run lfOK j25 B3_47_R.cR24 = true := run_sp B3_47_S18.ok B3_47_S19.ok
def j24 : Tree Lf := .sp 2 (mil 32820) B3_47_S17.t j25
theorem j24_ok : run lfOK j24 B3_47_R.cR23 = true := run_sp B3_47_S17.ok j25_ok
def j23 : Tree Lf := .sp 1 (mil 47500) B3_47_S16.t j24
theorem j23_ok : run lfOK j23 B3_47_R.cL22 = true := run_sp B3_47_S16.ok j24_ok
def j22 : Tree Lf := .sp 3 (mil 420907) j23 B3_47_S20.t
theorem j22_ok : run lfOK j22 B3_47_R.cL21 = true := run_sp j23_ok B3_47_S20.ok
def j26 : Tree Lf := .sp 3 (mil 420907) B3_47_S21.t B3_47_S22.t
theorem j26_ok : run lfOK j26 B3_47_R.cR21 = true := run_sp B3_47_S21.ok B3_47_S22.ok
def j21 : Tree Lf := .sp 2 (mil 33744) j22 j26
theorem j21_ok : run lfOK j21 B3_47_R.cL20 = true := run_sp j22_ok j26_ok
def j20 : Tree Lf := .sp 3 (mil 433662) j21 B3_47_S23.t
theorem j20_ok : run lfOK j20 B3_47_R.cR19 = true := run_sp j21_ok B3_47_S23.ok
def j19 : Tree Lf := .sp 2 (mil 31897) B3_47_S15.t j20
theorem j19_ok : run lfOK j19 B3_47_R.cL18 = true := run_sp B3_47_S15.ok j20_ok
def j18 : Tree Lf := .sp 3 (mil 459172) j19 B3_47_S24.t
theorem j18_ok : run lfOK j18 B3_47_R.cR17 = true := run_sp j19_ok B3_47_S24.ok
def j17 : Tree Lf := .sp 2 (mil 28203) B3_47_S14.t j18
theorem j17_ok : run lfOK j17 B3_47_R.cL16 = true := run_sp B3_47_S14.ok j18_ok
def j16 : Tree Lf := .sp 3 (mil 510191) j17 B3_47_S25.t
theorem j16_ok : run lfOK j16 B3_47_R.cR15 = true := run_sp j17_ok B3_47_S25.ok
def j15 : Tree Lf := .sp 2 (mil 20815) B3_47_S13.t j16
theorem j15_ok : run lfOK j15 B3_47_R.cL14 = true := run_sp B3_47_S13.ok j16_ok
def j14 : Tree Lf := .sp 3 (mil 612230) j15 B3_47_S26.t
theorem j14_ok : run lfOK j14 B3_47_R.cR13 = true := run_sp j15_ok B3_47_S26.ok
def j13 : Tree Lf := .sp 2 (mil 6040) B3_47_S12.t j14
theorem j13_ok : run lfOK j13 B3_47_R.cR1 = true := run_sp B3_47_S12.ok j14_ok
def j1 : Tree Lf := .sp 3 (mil 408153) j2 j13
theorem j1_ok : run lfOK j1 B3_47_R.k0 = true := run_sp j2_ok j13_ok

theorem rect : DHK4.Rect (1 / 2 + (45000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((528000 : ℕ) / 1000000) ((531500 : ℕ) / 1000000) :=
  tile_sound B3_47_R.r0 j1 B3_47_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_47
