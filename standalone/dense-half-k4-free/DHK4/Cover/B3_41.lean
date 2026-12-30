module

public import DHK4.Cover.B3_41_R
public import DHK4.Cover.B3_41_S0
public import DHK4.Cover.B3_41_S1
public import DHK4.Cover.B3_41_S2
public import DHK4.Cover.B3_41_S3
public import DHK4.Cover.B3_41_S4
public import DHK4.Cover.B3_41_S5
public import DHK4.Cover.B3_41_S6
public import DHK4.Cover.B3_41_S7
public import DHK4.Cover.B3_41_S8
public import DHK4.Cover.B3_41_S9
public import DHK4.Cover.B3_41_S10

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_41

def j10 : Tree Lf := .sp 2 (mil 31693) B3_41_S6.t B3_41_S7.t
theorem j10_ok : run lfOK j10 B3_41_R.cR9 = true := run_sp B3_41_S6.ok B3_41_S7.ok
def j9 : Tree Lf := .sp 3 (mil 396486) B3_41_S5.t j10
theorem j9_ok : run lfOK j9 B3_41_R.cR8 = true := run_sp B3_41_S5.ok j10_ok
def j8 : Tree Lf := .sp 2 (mil 29891) B3_41_S4.t j9
theorem j8_ok : run lfOK j8 B3_41_R.cL7 = true := run_sp B3_41_S4.ok j9_ok
def j7 : Tree Lf := .sp 3 (mil 419809) j8 B3_41_S8.t
theorem j7_ok : run lfOK j7 B3_41_R.cR6 = true := run_sp j8_ok B3_41_S8.ok
def j6 : Tree Lf := .sp 2 (mil 26287) B3_41_S3.t j7
theorem j6_ok : run lfOK j6 B3_41_R.cL5 = true := run_sp B3_41_S3.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 466455) j6 B3_41_S9.t
theorem j5_ok : run lfOK j5 B3_41_R.cR4 = true := run_sp j6_ok B3_41_S9.ok
def j4 : Tree Lf := .sp 2 (mil 19079) B3_41_S2.t j5
theorem j4_ok : run lfOK j4 B3_41_R.cL3 = true := run_sp B3_41_S2.ok j5_ok
def j3 : Tree Lf := .sp 3 (mil 559746) j4 B3_41_S10.t
theorem j3_ok : run lfOK j3 B3_41_R.cR2 = true := run_sp j4_ok B3_41_S10.ok
def j2 : Tree Lf := .sp 2 (mil 4662) B3_41_S1.t j3
theorem j2_ok : run lfOK j2 B3_41_R.cR1 = true := run_sp B3_41_S1.ok j3_ok
def j1 : Tree Lf := .sp 3 (mil 373164) B3_41_S0.t j2
theorem j1_ok : run lfOK j1 B3_41_R.k0 = true := run_sp B3_41_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (50000 : ℕ) / 1000000) (1 / 2 + (55000 : ℕ) / 1000000) ((531500 : ℕ) / 1000000) ((535000 : ℕ) / 1000000) :=
  tile_sound B3_41_R.r0 j1 B3_41_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_41
