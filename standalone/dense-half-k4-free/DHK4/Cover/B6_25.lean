module

public import DHK4.Cover.B6_25_R
public import DHK4.Cover.B6_25_S0
public import DHK4.Cover.B6_25_S1
public import DHK4.Cover.B6_25_S2
public import DHK4.Cover.B6_25_S3
public import DHK4.Cover.B6_25_S4
public import DHK4.Cover.B6_25_S5
public import DHK4.Cover.B6_25_S6
public import DHK4.Cover.B6_25_S7
public import DHK4.Cover.B6_25_S8
public import DHK4.Cover.B6_25_S9
public import DHK4.Cover.B6_25_S10
public import DHK4.Cover.B6_25_S11
public import DHK4.Cover.B6_25_S12
public import DHK4.Cover.B6_25_S13
public import DHK4.Cover.B6_25_S14

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_25

def j10 : Tree Lf := .sp 1 (mil 46500) B6_25_S4.t B6_25_S5.t
theorem j10_ok : run lfOK j10 B6_25_R.cL9 = true := run_sp B6_25_S4.ok B6_25_S5.ok
def j9 : Tree Lf := .sp 2 (mil 152) j10 B6_25_S6.t
theorem j9_ok : run lfOK j9 B6_25_R.cR8 = true := run_sp j10_ok B6_25_S6.ok
def j8 : Tree Lf := .sp 3 (mil 162372) B6_25_S3.t j9
theorem j8_ok : run lfOK j8 B6_25_R.cL7 = true := run_sp B6_25_S3.ok j9_ok
def j7 : Tree Lf := .sp 2 (mil 2560) j8 B6_25_S7.t
theorem j7_ok : run lfOK j7 B6_25_R.cR6 = true := run_sp j8_ok B6_25_S7.ok
def j6 : Tree Lf := .sp 3 (mil 139176) B6_25_S2.t j7
theorem j6_ok : run lfOK j6 B6_25_R.cL5 = true := run_sp B6_25_S2.ok j7_ok
def j5 : Tree Lf := .sp 2 (mil 7375) j6 B6_25_S8.t
theorem j5_ok : run lfOK j5 B6_25_R.cR4 = true := run_sp j6_ok B6_25_S8.ok
def j4 : Tree Lf := .sp 3 (mil 92784) B6_25_S1.t j5
theorem j4_ok : run lfOK j4 B6_25_R.cL3 = true := run_sp B6_25_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil 17006) j4 B6_25_S9.t
theorem j3_ok : run lfOK j3 B6_25_R.cL2 = true := run_sp j4_ok B6_25_S9.ok
def j14 : Tree Lf := .sp 3 (mil 231961) B6_25_S12.t B6_25_S13.t
theorem j14_ok : run lfOK j14 B6_25_R.cR13 = true := run_sp B6_25_S12.ok B6_25_S13.ok
def j13 : Tree Lf := .sp 2 (mil 26637) B6_25_S11.t j14
theorem j13_ok : run lfOK j13 B6_25_R.cL12 = true := run_sp B6_25_S11.ok j14_ok
def j12 : Tree Lf := .sp 3 (mil 278353) j13 B6_25_S14.t
theorem j12_ok : run lfOK j12 B6_25_R.cR11 = true := run_sp j13_ok B6_25_S14.ok
def j11 : Tree Lf := .sp 2 (mil 17006) B6_25_S10.t j12
theorem j11_ok : run lfOK j11 B6_25_R.cR2 = true := run_sp B6_25_S10.ok j12_ok
def j2 : Tree Lf := .sp 3 (mil 185569) j3 j11
theorem j2_ok : run lfOK j2 B6_25_R.cR1 = true := run_sp j3_ok j11_ok
def j1 : Tree Lf := .sp 2 (mil (-2255)) B6_25_S0.t j2
theorem j1_ok : run lfOK j1 B6_25_R.k0 = true := run_sp B6_25_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (43000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((606000 : ℕ) / 1000000) ((612000 : ℕ) / 1000000) :=
  tile_sound B6_25_R.r0 j1 B6_25_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_25
