module

public import DHK4.Cover.B6_30_R
public import DHK4.Cover.B6_30_S0
public import DHK4.Cover.B6_30_S1
public import DHK4.Cover.B6_30_S2
public import DHK4.Cover.B6_30_S3
public import DHK4.Cover.B6_30_S4
public import DHK4.Cover.B6_30_S5
public import DHK4.Cover.B6_30_S6
public import DHK4.Cover.B6_30_S7
public import DHK4.Cover.B6_30_S8
public import DHK4.Cover.B6_30_S9
public import DHK4.Cover.B6_30_S10

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_30

def j2 : Tree Lf := .sp 3 (mil 194365) B6_30_S0.t B6_30_S1.t
theorem j2_ok : run lfOK j2 B6_30_R.cL1 = true := run_sp B6_30_S0.ok B6_30_S1.ok
def j10 : Tree Lf := .sp 3 (mil 170069) B6_30_S4.t B6_30_S5.t
theorem j10_ok : run lfOK j10 B6_30_R.cL9 = true := run_sp B6_30_S4.ok B6_30_S5.ok
def j9 : Tree Lf := .sp 2 (mil 2610) j10 B6_30_S6.t
theorem j9_ok : run lfOK j9 B6_30_R.cL8 = true := run_sp j10_ok B6_30_S6.ok
def j8 : Tree Lf := .sp 1 (mil 60000) j9 B6_30_S7.t
theorem j8_ok : run lfOK j8 B6_30_R.cR7 = true := run_sp j9_ok B6_30_S7.ok
def j7 : Tree Lf := .sp 3 (mil 145773) B6_30_S3.t j8
theorem j7_ok : run lfOK j7 B6_30_R.cL6 = true := run_sp B6_30_S3.ok j8_ok
def j6 : Tree Lf := .sp 2 (mil 7114) j7 B6_30_S8.t
theorem j6_ok : run lfOK j6 B6_30_R.cR5 = true := run_sp j7_ok B6_30_S8.ok
def j5 : Tree Lf := .sp 3 (mil 97182) B6_30_S2.t j6
theorem j5_ok : run lfOK j5 B6_30_R.cL4 = true := run_sp B6_30_S2.ok j6_ok
def j4 : Tree Lf := .sp 2 (mil 16123) j5 B6_30_S9.t
theorem j4_ok : run lfOK j4 B6_30_R.cL3 = true := run_sp j5_ok B6_30_S9.ok
def j3 : Tree Lf := .sp 3 (mil 194365) j4 B6_30_S10.t
theorem j3_ok : run lfOK j3 B6_30_R.cR1 = true := run_sp j4_ok B6_30_S10.ok
def j1 : Tree Lf := .sp 2 (mil (-1894)) j2 j3
theorem j1_ok : run lfOK j1 B6_30_R.k0 = true := run_sp j2_ok j3_ok

theorem rect : DHK4.Rect (1 / 2 + (50000 : ℕ) / 1000000) (1 / 2 + (70000 : ℕ) / 1000000) ((594000 : ℕ) / 1000000) ((600000 : ℕ) / 1000000) :=
  tile_sound B6_30_R.r0 j1 B6_30_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_30
