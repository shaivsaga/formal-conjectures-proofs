module

public import DHK4.Cover.B5_34_R
public import DHK4.Cover.B5_34_S0
public import DHK4.Cover.B5_34_S1
public import DHK4.Cover.B5_34_S2
public import DHK4.Cover.B5_34_S3
public import DHK4.Cover.B5_34_S4
public import DHK4.Cover.B5_34_S5
public import DHK4.Cover.B5_34_S6

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_34

def j6 : Tree Lf := .sp 3 (mil 322923) B5_34_S4.t B5_34_S5.t
theorem j6_ok : run lfOK j6 B5_34_R.cR5 = true := run_sp B5_34_S4.ok B5_34_S5.ok
def j5 : Tree Lf := .sp 2 (mil 34664) B5_34_S3.t j6
theorem j5_ok : run lfOK j5 B5_34_R.cL4 = true := run_sp B5_34_S3.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 387508) j5 B5_34_S6.t
theorem j4_ok : run lfOK j4 B5_34_R.cR3 = true := run_sp j5_ok B5_34_S6.ok
def j3 : Tree Lf := .sp 2 (mil 25551) B5_34_S2.t j4
theorem j3_ok : run lfOK j3 B5_34_R.cR2 = true := run_sp B5_34_S2.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 258339) B5_34_S1.t j3
theorem j2_ok : run lfOK j2 B5_34_R.cR1 = true := run_sp B5_34_S1.ok j3_ok
def j1 : Tree Lf := .sp 2 (mil 7324) B5_34_S0.t j2
theorem j1_ok : run lfOK j1 B5_34_R.k0 = true := run_sp B5_34_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (30000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((554000 : ℕ) / 1000000) ((560000 : ℕ) / 1000000) :=
  tile_sound B5_34_R.r0 j1 B5_34_R.root_ok j1_ok

end DHK4.Cover.Cov.B5_34
