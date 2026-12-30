module

public import DHK4.Cover.B3_32_R
public import DHK4.Cover.B3_32_S0
public import DHK4.Cover.B3_32_S1
public import DHK4.Cover.B3_32_S2
public import DHK4.Cover.B3_32_S3
public import DHK4.Cover.B3_32_S4
public import DHK4.Cover.B3_32_S5
public import DHK4.Cover.B3_32_S6
public import DHK4.Cover.B3_32_S7
public import DHK4.Cover.B3_32_S8
public import DHK4.Cover.B3_32_S9

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_32

def j9 : Tree Lf := .sp 3 (mil 404970) B3_32_S5.t B3_32_S6.t
theorem j9_ok : run lfOK j9 B3_32_R.cR8 = true := run_sp B3_32_S5.ok B3_32_S6.ok
def j8 : Tree Lf := .sp 2 (mil 33517) B3_32_S4.t j9
theorem j8_ok : run lfOK j8 B3_32_R.cL7 = true := run_sp B3_32_S4.ok j9_ok
def j7 : Tree Lf := .sp 3 (mil 428792) j8 B3_32_S7.t
theorem j7_ok : run lfOK j7 B3_32_R.cR6 = true := run_sp j8_ok B3_32_S7.ok
def j6 : Tree Lf := .sp 2 (mil 29715) B3_32_S3.t j7
theorem j6_ok : run lfOK j6 B3_32_R.cL5 = true := run_sp B3_32_S3.ok j7_ok
def j5 : Tree Lf := .sp 3 (mil 476436) j6 B3_32_S8.t
theorem j5_ok : run lfOK j5 B3_32_R.cR4 = true := run_sp j6_ok B3_32_S8.ok
def j4 : Tree Lf := .sp 2 (mil 22111) B3_32_S2.t j5
theorem j4_ok : run lfOK j4 B3_32_R.cL3 = true := run_sp B3_32_S2.ok j5_ok
def j3 : Tree Lf := .sp 3 (mil 571724) j4 B3_32_S9.t
theorem j3_ok : run lfOK j3 B3_32_R.cR2 = true := run_sp j4_ok B3_32_S9.ok
def j2 : Tree Lf := .sp 2 (mil 6904) B3_32_S1.t j3
theorem j2_ok : run lfOK j2 B3_32_R.cR1 = true := run_sp B3_32_S1.ok j3_ok
def j1 : Tree Lf := .sp 3 (mil 381149) B3_32_S0.t j2
theorem j1_ok : run lfOK j1 B3_32_R.k0 = true := run_sp B3_32_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (40000 : ℕ) / 1000000) (1 / 2 + (41250 : ℕ) / 1000000) ((530625 : ℕ) / 1000000) ((531500 : ℕ) / 1000000) :=
  tile_sound B3_32_R.r0 j1 B3_32_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_32
