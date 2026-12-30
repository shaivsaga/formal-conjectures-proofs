module

public import DHK4.Cover.B6_26_R
public import DHK4.Cover.B6_26_S0
public import DHK4.Cover.B6_26_S1
public import DHK4.Cover.B6_26_S2
public import DHK4.Cover.B6_26_S3
public import DHK4.Cover.B6_26_S4
public import DHK4.Cover.B6_26_S5
public import DHK4.Cover.B6_26_S6
public import DHK4.Cover.B6_26_S7
public import DHK4.Cover.B6_26_S8
public import DHK4.Cover.B6_26_S9
public import DHK4.Cover.B6_26_S10
public import DHK4.Cover.B6_26_S11
public import DHK4.Cover.B6_26_S12

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_26

def j10 : Tree Lf := .sp 3 (mil 177790) B6_26_S4.t B6_26_S5.t
theorem j10_ok : run lfOK j10 B6_26_R.cL9 = true := run_sp B6_26_S4.ok B6_26_S5.ok
def j9 : Tree Lf := .sp 2 (mil 867) j10 B6_26_S6.t
theorem j9_ok : run lfOK j9 B6_26_R.cR8 = true := run_sp j10_ok B6_26_S6.ok
def j8 : Tree Lf := .sp 3 (mil 165937) B6_26_S3.t j9
theorem j8_ok : run lfOK j8 B6_26_R.cL7 = true := run_sp B6_26_S3.ok j9_ok
def j7 : Tree Lf := .sp 2 (mil 3232) j8 B6_26_S7.t
theorem j7_ok : run lfOK j7 B6_26_R.cR6 = true := run_sp j8_ok B6_26_S7.ok
def j6 : Tree Lf := .sp 3 (mil 142232) B6_26_S2.t j7
theorem j6_ok : run lfOK j6 B6_26_R.cL5 = true := run_sp B6_26_S2.ok j7_ok
def j5 : Tree Lf := .sp 2 (mil 7962) j6 B6_26_S8.t
theorem j5_ok : run lfOK j5 B6_26_R.cR4 = true := run_sp j6_ok B6_26_S8.ok
def j4 : Tree Lf := .sp 3 (mil 94821) B6_26_S1.t j5
theorem j4_ok : run lfOK j4 B6_26_R.cL3 = true := run_sp B6_26_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil 17423) j4 B6_26_S9.t
theorem j3_ok : run lfOK j3 B6_26_R.cL2 = true := run_sp j4_ok B6_26_S9.ok
def j12 : Tree Lf := .sp 3 (mil 284464) B6_26_S11.t B6_26_S12.t
theorem j12_ok : run lfOK j12 B6_26_R.cR11 = true := run_sp B6_26_S11.ok B6_26_S12.ok
def j11 : Tree Lf := .sp 2 (mil 17423) B6_26_S10.t j12
theorem j11_ok : run lfOK j11 B6_26_R.cR2 = true := run_sp B6_26_S10.ok j12_ok
def j2 : Tree Lf := .sp 3 (mil 189643) j3 j11
theorem j2_ok : run lfOK j2 B6_26_R.cR1 = true := run_sp j3_ok j11_ok
def j1 : Tree Lf := .sp 2 (mil (-1498)) B6_26_S0.t j2
theorem j1_ok : run lfOK j1 B6_26_R.k0 = true := run_sp B6_26_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (43000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((600000 : ℕ) / 1000000) ((606000 : ℕ) / 1000000) :=
  tile_sound B6_26_R.r0 j1 B6_26_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_26
