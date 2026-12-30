module

public import DHK4.Cover.B6_29_R
public import DHK4.Cover.B6_29_S0
public import DHK4.Cover.B6_29_S1
public import DHK4.Cover.B6_29_S2
public import DHK4.Cover.B6_29_S3
public import DHK4.Cover.B6_29_S4
public import DHK4.Cover.B6_29_S5
public import DHK4.Cover.B6_29_S6
public import DHK4.Cover.B6_29_S7
public import DHK4.Cover.B6_29_S8
public import DHK4.Cover.B6_29_S9
public import DHK4.Cover.B6_29_S10
public import DHK4.Cover.B6_29_S11
public import DHK4.Cover.B6_29_S12
public import DHK4.Cover.B6_29_S13
public import DHK4.Cover.B6_29_S14
public import DHK4.Cover.B6_29_S15

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_29

def j8 : Tree Lf := .sp 3 (mil 170069) B6_29_S5.t B6_29_S6.t
theorem j8_ok : run lfOK j8 B6_29_R.cR7 = true := run_sp B6_29_S5.ok B6_29_S6.ok
def j7 : Tree Lf := .sp 2 (mil (-5402)) B6_29_S4.t j8
theorem j7_ok : run lfOK j7 B6_29_R.cR6 = true := run_sp B6_29_S4.ok j8_ok
def j6 : Tree Lf := .sp 3 (mil 145773) B6_29_S3.t j7
theorem j6_ok : run lfOK j6 B6_29_R.cR5 = true := run_sp B6_29_S3.ok j7_ok
def j5 : Tree Lf := .sp 2 (mil (-10049)) B6_29_S2.t j6
theorem j5_ok : run lfOK j5 B6_29_R.cR4 = true := run_sp B6_29_S2.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 97182) B6_29_S1.t j5
theorem j4_ok : run lfOK j4 B6_29_R.cR3 = true := run_sp B6_29_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil (-19342)) B6_29_S0.t j4
theorem j3_ok : run lfOK j3 B6_29_R.cL2 = true := run_sp B6_29_S0.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 194365) j3 B6_29_S7.t
theorem j2_ok : run lfOK j2 B6_29_R.cL1 = true := run_sp j3_ok B6_29_S7.ok
def j15 : Tree Lf := .sp 3 (mil 170069) B6_29_S10.t B6_29_S11.t
theorem j15_ok : run lfOK j15 B6_29_R.cL14 = true := run_sp B6_29_S10.ok B6_29_S11.ok
def j14 : Tree Lf := .sp 2 (mil 3891) j15 B6_29_S12.t
theorem j14_ok : run lfOK j14 B6_29_R.cR13 = true := run_sp j15_ok B6_29_S12.ok
def j13 : Tree Lf := .sp 3 (mil 145773) B6_29_S9.t j14
theorem j13_ok : run lfOK j13 B6_29_R.cL12 = true := run_sp B6_29_S9.ok j14_ok
def j12 : Tree Lf := .sp 2 (mil 8538) j13 B6_29_S13.t
theorem j12_ok : run lfOK j12 B6_29_R.cR11 = true := run_sp j13_ok B6_29_S13.ok
def j11 : Tree Lf := .sp 3 (mil 97182) B6_29_S8.t j12
theorem j11_ok : run lfOK j11 B6_29_R.cL10 = true := run_sp B6_29_S8.ok j12_ok
def j10 : Tree Lf := .sp 2 (mil 17832) j11 B6_29_S14.t
theorem j10_ok : run lfOK j10 B6_29_R.cL9 = true := run_sp j11_ok B6_29_S14.ok
def j9 : Tree Lf := .sp 3 (mil 194365) j10 B6_29_S15.t
theorem j9_ok : run lfOK j9 B6_29_R.cR1 = true := run_sp j10_ok B6_29_S15.ok
def j1 : Tree Lf := .sp 2 (mil (-755)) j2 j9
theorem j1_ok : run lfOK j1 B6_29_R.k0 = true := run_sp j2_ok j9_ok

theorem rect : DHK4.Rect (1 / 2 + (43000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((594000 : ℕ) / 1000000) ((600000 : ℕ) / 1000000) :=
  tile_sound B6_29_R.r0 j1 B6_29_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_29
