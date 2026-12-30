module

public import DHK4.Cover.B3_31_R
public import DHK4.Cover.B3_31_S0
public import DHK4.Cover.B3_31_S1
public import DHK4.Cover.B3_31_S2
public import DHK4.Cover.B3_31_S3
public import DHK4.Cover.B3_31_S4
public import DHK4.Cover.B3_31_S5
public import DHK4.Cover.B3_31_S6
public import DHK4.Cover.B3_31_S7
public import DHK4.Cover.B3_31_S8
public import DHK4.Cover.B3_31_S9

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_31

def j9 : Tree Lf := .sp 3 (mil 413963) B3_31_S5.t B3_31_S6.t
theorem j9_ok : run lfOK j9 B3_31_R.cR8 = true := run_sp B3_31_S5.ok B3_31_S6.ok
def j8 : Tree Lf := .sp 2 (mil 29565) B3_31_S4.t j9
theorem j8_ok : run lfOK j8 B3_31_R.cL7 = true := run_sp B3_31_S4.ok j9_ok
def j7 : Tree Lf := .sp 3 (mil 438314) j8 B3_31_S7.t
theorem j7_ok : run lfOK j7 B3_31_R.cR6 = true := run_sp j8_ok B3_31_S7.ok
def j6 : Tree Lf := .sp 2 (mil 26027) B3_31_S3.t j7
theorem j6_ok : run lfOK j6 B3_31_R.cL5 = true := run_sp B3_31_S3.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 487016) j6 B3_31_S8.t
theorem j5_ok : run lfOK j5 B3_31_R.cR4 = true := run_sp j6_ok B3_31_S8.ok
def j4 : Tree Lf := .sp 2 (mil 18950) B3_31_S2.t j5
theorem j4_ok : run lfOK j4 B3_31_R.cL3 = true := run_sp B3_31_S2.ok j5_ok
def j3 : Tree Lf := .sp 3 (mil 584419) j4 B3_31_S9.t
theorem j3_ok : run lfOK j3 B3_31_R.cR2 = true := run_sp j4_ok B3_31_S9.ok
def j2 : Tree Lf := .sp 2 (mil 4797) B3_31_S1.t j3
theorem j2_ok : run lfOK j2 B3_31_R.cR1 = true := run_sp B3_31_S1.ok j3_ok
def j1 : Tree Lf := .sp 3 (mil 389613) B3_31_S0.t j2
theorem j1_ok : run lfOK j1 B3_31_R.k0 = true := run_sp B3_31_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (50000 : ℕ) / 1000000) (1 / 2 + (52500 : ℕ) / 1000000) ((529750 : ℕ) / 1000000) ((531500 : ℕ) / 1000000) :=
  tile_sound B3_31_R.r0 j1 B3_31_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_31
