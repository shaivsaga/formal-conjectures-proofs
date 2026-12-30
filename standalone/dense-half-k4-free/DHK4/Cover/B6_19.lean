module

public import DHK4.Cover.B6_19_R
public import DHK4.Cover.B6_19_S0
public import DHK4.Cover.B6_19_S1
public import DHK4.Cover.B6_19_S2
public import DHK4.Cover.B6_19_S3
public import DHK4.Cover.B6_19_S4
public import DHK4.Cover.B6_19_S5
public import DHK4.Cover.B6_19_S6
public import DHK4.Cover.B6_19_S7
public import DHK4.Cover.B6_19_S8
public import DHK4.Cover.B6_19_S9

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_19

def j9 : Tree Lf := .sp 3 (mil 204792) B6_19_S2.t B6_19_S3.t
theorem j9_ok : run lfOK j9 B6_19_R.cL8 = true := run_sp B6_19_S2.ok B6_19_S3.ok
def j8 : Tree Lf := .sp 1 (mil 60000) j9 B6_19_S4.t
theorem j8_ok : run lfOK j8 B6_19_R.cL7 = true := run_sp j9_ok B6_19_S4.ok
def j7 : Tree Lf := .sp 2 (mil 393) j8 B6_19_S5.t
theorem j7_ok : run lfOK j7 B6_19_R.cL6 = true := run_sp j8_ok B6_19_S5.ok
def j6 : Tree Lf := .sp 3 (mil 227547) j7 B6_19_S6.t
theorem j6_ok : run lfOK j6 B6_19_R.cL5 = true := run_sp j7_ok B6_19_S6.ok
def j5 : Tree Lf := .sp 2 (mil 5185) j6 B6_19_S7.t
theorem j5_ok : run lfOK j5 B6_19_R.cL4 = true := run_sp j6_ok B6_19_S7.ok
def j4 : Tree Lf := .sp 3 (mil 273057) j5 B6_19_S8.t
theorem j4_ok : run lfOK j4 B6_19_R.cL3 = true := run_sp j5_ok B6_19_S8.ok
def j3 : Tree Lf := .sp 2 (mil 14768) j4 B6_19_S9.t
theorem j3_ok : run lfOK j3 B6_19_R.cR2 = true := run_sp j4_ok B6_19_S9.ok
def j2 : Tree Lf := .sp 3 (mil 182038) B6_19_S1.t j3
theorem j2_ok : run lfOK j2 B6_19_R.cR1 = true := run_sp B6_19_S1.ok j3_ok
def j1 : Tree Lf := .sp 2 (mil (-4398)) B6_19_S0.t j2
theorem j1_ok : run lfOK j1 B6_19_R.k0 = true := run_sp B6_19_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (50000 : ℕ) / 1000000) (1 / 2 + (70000 : ℕ) / 1000000) ((612000 : ℕ) / 1000000) ((620000 : ℕ) / 1000000) :=
  tile_sound B6_19_R.r0 j1 B6_19_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_19
