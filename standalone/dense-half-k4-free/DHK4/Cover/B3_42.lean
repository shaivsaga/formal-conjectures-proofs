module

public import DHK4.Cover.B3_42_R
public import DHK4.Cover.B3_42_S0
public import DHK4.Cover.B3_42_S1
public import DHK4.Cover.B3_42_S2
public import DHK4.Cover.B3_42_S3
public import DHK4.Cover.B3_42_S4
public import DHK4.Cover.B3_42_S5
public import DHK4.Cover.B3_42_S6
public import DHK4.Cover.B3_42_S7
public import DHK4.Cover.B3_42_S8
public import DHK4.Cover.B3_42_S9
public import DHK4.Cover.B3_42_S10
public import DHK4.Cover.B3_42_S11
public import DHK4.Cover.B3_42_S12
public import DHK4.Cover.B3_42_S13
public import DHK4.Cover.B3_42_S14
public import DHK4.Cover.B3_42_S15
public import DHK4.Cover.B3_42_S16
public import DHK4.Cover.B3_42_S17

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_42

def j7 : Tree Lf := .sp 3 (mil 326518) B3_42_S5.t B3_42_S6.t
theorem j7_ok : run lfOK j7 B3_42_R.cR6 = true := run_sp B3_42_S5.ok B3_42_S6.ok
def j6 : Tree Lf := .sp 2 (mil 29983) B3_42_S4.t j7
theorem j6_ok : run lfOK j6 B3_42_R.cR5 = true := run_sp B3_42_S4.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 279873) B3_42_S3.t j6
theorem j5_ok : run lfOK j5 B3_42_R.cR4 = true := run_sp B3_42_S3.ok j6_ok
def j4 : Tree Lf := .sp 2 (mil 22294) B3_42_S2.t j5
theorem j4_ok : run lfOK j4 B3_42_R.cR3 = true := run_sp B3_42_S2.ok j5_ok
def j3 : Tree Lf := .sp 3 (mil 186582) B3_42_S1.t j4
theorem j3_ok : run lfOK j3 B3_42_R.cR2 = true := run_sp B3_42_S1.ok j4_ok
def j2 : Tree Lf := .sp 2 (mil 6916) B3_42_S0.t j3
theorem j2_ok : run lfOK j2 B3_42_R.cL1 = true := run_sp B3_42_S0.ok j3_ok
def j17 : Tree Lf := .sp 3 (mil 384825) B3_42_S12.t B3_42_S13.t
theorem j17_ok : run lfOK j17 B3_42_R.cR16 = true := run_sp B3_42_S12.ok B3_42_S13.ok
def j16 : Tree Lf := .sp 2 (mil 35749) B3_42_S11.t j17
theorem j16_ok : run lfOK j16 B3_42_R.cL15 = true := run_sp B3_42_S11.ok j17_ok
def j15 : Tree Lf := .sp 3 (mil 396486) j16 B3_42_S14.t
theorem j15_ok : run lfOK j15 B3_42_R.cR14 = true := run_sp j16_ok B3_42_S14.ok
def j14 : Tree Lf := .sp 2 (mil 33827) B3_42_S10.t j15
theorem j14_ok : run lfOK j14 B3_42_R.cL13 = true := run_sp B3_42_S10.ok j15_ok
def j13 : Tree Lf := .sp 3 (mil 419809) j14 B3_42_S15.t
theorem j13_ok : run lfOK j13 B3_42_R.cR12 = true := run_sp j14_ok B3_42_S15.ok
def j12 : Tree Lf := .sp 2 (mil 29983) B3_42_S9.t j13
theorem j12_ok : run lfOK j12 B3_42_R.cL11 = true := run_sp B3_42_S9.ok j13_ok
def j11 : Tree Lf := .sp 3 (mil 466455) j12 B3_42_S16.t
theorem j11_ok : run lfOK j11 B3_42_R.cR10 = true := run_sp j12_ok B3_42_S16.ok
def j10 : Tree Lf := .sp 2 (mil 22294) B3_42_S8.t j11
theorem j10_ok : run lfOK j10 B3_42_R.cL9 = true := run_sp B3_42_S8.ok j11_ok
def j9 : Tree Lf := .sp 3 (mil 559746) j10 B3_42_S17.t
theorem j9_ok : run lfOK j9 B3_42_R.cR8 = true := run_sp j10_ok B3_42_S17.ok
def j8 : Tree Lf := .sp 2 (mil 6916) B3_42_S7.t j9
theorem j8_ok : run lfOK j8 B3_42_R.cR1 = true := run_sp B3_42_S7.ok j9_ok
def j1 : Tree Lf := .sp 3 (mil 373164) j2 j8
theorem j1_ok : run lfOK j1 B3_42_R.k0 = true := run_sp j2_ok j8_ok

theorem rect : DHK4.Rect (1 / 2 + (40000 : ℕ) / 1000000) (1 / 2 + (42500 : ℕ) / 1000000) ((531500 : ℕ) / 1000000) ((533250 : ℕ) / 1000000) :=
  tile_sound B3_42_R.r0 j1 B3_42_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_42
