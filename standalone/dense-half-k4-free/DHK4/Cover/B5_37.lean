module

public import DHK4.Cover.B5_37_R
public import DHK4.Cover.B5_37_S0
public import DHK4.Cover.B5_37_S1
public import DHK4.Cover.B5_37_S2
public import DHK4.Cover.B5_37_S3
public import DHK4.Cover.B5_37_S4
public import DHK4.Cover.B5_37_S5
public import DHK4.Cover.B5_37_S6
public import DHK4.Cover.B5_37_S7
public import DHK4.Cover.B5_37_S8
public import DHK4.Cover.B5_37_S9
public import DHK4.Cover.B5_37_S10
public import DHK4.Cover.B5_37_S11
public import DHK4.Cover.B5_37_S12
public import DHK4.Cover.B5_37_S13
public import DHK4.Cover.B5_37_S14
public import DHK4.Cover.B5_37_S15
public import DHK4.Cover.B5_37_S16
public import DHK4.Cover.B5_37_S17
public import DHK4.Cover.B5_37_S18

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_37

def j10 : Tree Lf := .sp 3 (mil 242192) B5_37_S8.t B5_37_S9.t
theorem j10_ok : run lfOK j10 B5_37_R.cR9 = true := run_sp B5_37_S8.ok B5_37_S9.ok
def j9 : Tree Lf := .sp 2 (mil 41115) B5_37_S7.t j10
theorem j9_ok : run lfOK j9 B5_37_R.cR8 = true := run_sp B5_37_S7.ok j10_ok
def j8 : Tree Lf := .sp 3 (mil 226046) B5_37_S6.t j9
theorem j8_ok : run lfOK j8 B5_37_R.cR7 = true := run_sp B5_37_S6.ok j9_ok
def j7 : Tree Lf := .sp 2 (mil 38862) B5_37_S5.t j8
theorem j7_ok : run lfOK j7 B5_37_R.cR6 = true := run_sp B5_37_S5.ok j8_ok
def j6 : Tree Lf := .sp 3 (mil 193754) B5_37_S4.t j7
theorem j6_ok : run lfOK j6 B5_37_R.cR5 = true := run_sp B5_37_S4.ok j7_ok
def j5 : Tree Lf := .sp 2 (mil 34357) B5_37_S3.t j6
theorem j5_ok : run lfOK j5 B5_37_R.cR4 = true := run_sp B5_37_S3.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 129169) B5_37_S2.t j5
theorem j4_ok : run lfOK j4 B5_37_R.cR3 = true := run_sp B5_37_S2.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil 25346) B5_37_S1.t j4
theorem j3_ok : run lfOK j3 B5_37_R.cL2 = true := run_sp B5_37_S1.ok j4_ok
def j18 : Tree Lf := .sp 3 (mil 274485) B5_37_S14.t B5_37_S15.t
theorem j18_ok : run lfOK j18 B5_37_R.cR17 = true := run_sp B5_37_S14.ok B5_37_S15.ok
def j17 : Tree Lf := .sp 2 (mil 41115) B5_37_S13.t j18
theorem j17_ok : run lfOK j17 B5_37_R.cL16 = true := run_sp B5_37_S13.ok j18_ok
def j16 : Tree Lf := .sp 3 (mil 290631) j17 B5_37_S16.t
theorem j16_ok : run lfOK j16 B5_37_R.cR15 = true := run_sp j17_ok B5_37_S16.ok
def j15 : Tree Lf := .sp 2 (mil 38862) B5_37_S12.t j16
theorem j15_ok : run lfOK j15 B5_37_R.cL14 = true := run_sp B5_37_S12.ok j16_ok
def j14 : Tree Lf := .sp 3 (mil 322923) j15 B5_37_S17.t
theorem j14_ok : run lfOK j14 B5_37_R.cR13 = true := run_sp j15_ok B5_37_S17.ok
def j13 : Tree Lf := .sp 2 (mil 34357) B5_37_S11.t j14
theorem j13_ok : run lfOK j13 B5_37_R.cL12 = true := run_sp B5_37_S11.ok j14_ok
def j12 : Tree Lf := .sp 3 (mil 387508) j13 B5_37_S18.t
theorem j12_ok : run lfOK j12 B5_37_R.cR11 = true := run_sp j13_ok B5_37_S18.ok
def j11 : Tree Lf := .sp 2 (mil 25346) B5_37_S10.t j12
theorem j11_ok : run lfOK j11 B5_37_R.cR2 = true := run_sp B5_37_S10.ok j12_ok
def j2 : Tree Lf := .sp 3 (mil 258339) j3 j11
theorem j2_ok : run lfOK j2 B5_37_R.cR1 = true := run_sp j3_ok j11_ok
def j1 : Tree Lf := .sp 2 (mil 7325) B5_37_S0.t j2
theorem j1_ok : run lfOK j1 B5_37_R.k0 = true := run_sp B5_37_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (24000 : ℕ) / 1000000) (1 / 2 + (26000 : ℕ) / 1000000) ((554000 : ℕ) / 1000000) ((558000 : ℕ) / 1000000) :=
  tile_sound B5_37_R.r0 j1 B5_37_R.root_ok j1_ok

end DHK4.Cover.Cov.B5_37
