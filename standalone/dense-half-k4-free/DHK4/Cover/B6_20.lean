module

public import DHK4.Cover.B6_20_R
public import DHK4.Cover.B6_20_S0
public import DHK4.Cover.B6_20_S1
public import DHK4.Cover.B6_20_S2
public import DHK4.Cover.B6_20_S3
public import DHK4.Cover.B6_20_S4
public import DHK4.Cover.B6_20_S5
public import DHK4.Cover.B6_20_S6

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_20

def j6 : Tree Lf := .sp 3 (mil 145773) B6_20_S3.t B6_20_S4.t
theorem j6_ok : run lfOK j6 B6_20_R.cR5 = true := run_sp B6_20_S3.ok B6_20_S4.ok
def j5 : Tree Lf := .sp 2 (mil (-8964)) B6_20_S2.t j6
theorem j5_ok : run lfOK j5 B6_20_R.cR4 = true := run_sp B6_20_S2.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 97182) B6_20_S1.t j5
theorem j4_ok : run lfOK j4 B6_20_R.cR3 = true := run_sp B6_20_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil (-18619)) B6_20_S0.t j4
theorem j3_ok : run lfOK j3 B6_20_R.cL2 = true := run_sp B6_20_S0.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 194365) j3 B6_20_S5.t
theorem j2_ok : run lfOK j2 B6_20_R.cL1 = true := run_sp j3_ok B6_20_S5.ok
def j1 : Tree Lf := .sp 2 (mil 692) j2 B6_20_S6.t
theorem j1_ok : run lfOK j1 B6_20_R.k0 = true := run_sp j2_ok B6_20_S6.ok

theorem rect : DHK4.Rect (1 / 2 + (36000 : ℕ) / 1000000) (1 / 2 + (43000 : ℕ) / 1000000) ((594000 : ℕ) / 1000000) ((600000 : ℕ) / 1000000) :=
  tile_sound B6_20_R.r0 j1 B6_20_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_20
