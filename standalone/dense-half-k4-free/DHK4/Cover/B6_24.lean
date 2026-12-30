module

public import DHK4.Cover.B6_24_R
public import DHK4.Cover.B6_24_S0
public import DHK4.Cover.B6_24_S1
public import DHK4.Cover.B6_24_S2
public import DHK4.Cover.B6_24_S3
public import DHK4.Cover.B6_24_S4
public import DHK4.Cover.B6_24_S5
public import DHK4.Cover.B6_24_S6
public import DHK4.Cover.B6_24_S7
public import DHK4.Cover.B6_24_S8
public import DHK4.Cover.B6_24_S9
public import DHK4.Cover.B6_24_S10
public import DHK4.Cover.B6_24_S11

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_24

def j11 : Tree Lf := .sp 1 (mil 55000) B6_24_S2.t B6_24_S3.t
theorem j11_ok : run lfOK j11 B6_24_R.cL10 = true := run_sp B6_24_S2.ok B6_24_S3.ok
def j10 : Tree Lf := .sp 2 (mil (-1050)) j11 B6_24_S4.t
theorem j10_ok : run lfOK j10 B6_24_R.cL9 = true := run_sp j11_ok B6_24_S4.ok
def j9 : Tree Lf := .sp 3 (mil 208765) j10 B6_24_S5.t
theorem j9_ok : run lfOK j9 B6_24_R.cL8 = true := run_sp j10_ok B6_24_S5.ok
def j8 : Tree Lf := .sp 1 (mil 60000) j9 B6_24_S6.t
theorem j8_ok : run lfOK j8 B6_24_R.cL7 = true := run_sp j9_ok B6_24_S6.ok
def j7 : Tree Lf := .sp 2 (mil 1287) j8 B6_24_S7.t
theorem j7_ok : run lfOK j7 B6_24_R.cL6 = true := run_sp j8_ok B6_24_S7.ok
def j6 : Tree Lf := .sp 3 (mil 231961) j7 B6_24_S8.t
theorem j6_ok : run lfOK j6 B6_24_R.cL5 = true := run_sp j7_ok B6_24_S8.ok
def j5 : Tree Lf := .sp 2 (mil 5961) j6 B6_24_S9.t
theorem j5_ok : run lfOK j5 B6_24_R.cL4 = true := run_sp j6_ok B6_24_S9.ok
def j4 : Tree Lf := .sp 3 (mil 278353) j5 B6_24_S10.t
theorem j4_ok : run lfOK j4 B6_24_R.cL3 = true := run_sp j5_ok B6_24_S10.ok
def j3 : Tree Lf := .sp 2 (mil 15309) j4 B6_24_S11.t
theorem j3_ok : run lfOK j3 B6_24_R.cR2 = true := run_sp j4_ok B6_24_S11.ok
def j2 : Tree Lf := .sp 3 (mil 185569) B6_24_S1.t j3
theorem j2_ok : run lfOK j2 B6_24_R.cR1 = true := run_sp B6_24_S1.ok j3_ok
def j1 : Tree Lf := .sp 2 (mil (-3386)) B6_24_S0.t j2
theorem j1_ok : run lfOK j1 B6_24_R.k0 = true := run_sp B6_24_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (50000 : ℕ) / 1000000) (1 / 2 + (70000 : ℕ) / 1000000) ((606000 : ℕ) / 1000000) ((612000 : ℕ) / 1000000) :=
  tile_sound B6_24_R.r0 j1 B6_24_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_24
