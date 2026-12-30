module

public import DHK4.Cover.B5_47_R
public import DHK4.Cover.B5_47_S0
public import DHK4.Cover.B5_47_S1
public import DHK4.Cover.B5_47_S2
public import DHK4.Cover.B5_47_S3
public import DHK4.Cover.B5_47_S4
public import DHK4.Cover.B5_47_S5
public import DHK4.Cover.B5_47_S6
public import DHK4.Cover.B5_47_S7
public import DHK4.Cover.B5_47_S8
public import DHK4.Cover.B5_47_S9
public import DHK4.Cover.B5_47_S10
public import DHK4.Cover.B5_47_S11
public import DHK4.Cover.B5_47_S12

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_47

def j6 : Tree Lf := .sp 3 (mil 151427) B5_47_S3.t B5_47_S4.t
theorem j6_ok : run lfOK j6 B5_47_R.cR5 = true := run_sp B5_47_S3.ok B5_47_S4.ok
def j5 : Tree Lf := .sp 2 (mil (-9717)) B5_47_S2.t j6
theorem j5_ok : run lfOK j5 B5_47_R.cR4 = true := run_sp B5_47_S2.ok j6_ok
def j4 : Tree Lf := .sp 3 (mil 100951) B5_47_S1.t j5
theorem j4_ok : run lfOK j4 B5_47_R.cR3 = true := run_sp B5_47_S1.ok j5_ok
def j3 : Tree Lf := .sp 2 (mil (-18506)) B5_47_S0.t j4
theorem j3_ok : run lfOK j3 B5_47_R.cL2 = true := run_sp B5_47_S0.ok j4_ok
def j2 : Tree Lf := .sp 3 (mil 201903) j3 B5_47_S5.t
theorem j2_ok : run lfOK j2 B5_47_R.cL1 = true := run_sp j3_ok B5_47_S5.ok
def j12 : Tree Lf := .sp 1 (mil 60000) B5_47_S8.t B5_47_S9.t
theorem j12_ok : run lfOK j12 B5_47_R.cR11 = true := run_sp B5_47_S8.ok B5_47_S9.ok
def j11 : Tree Lf := .sp 3 (mil 151427) B5_47_S7.t j12
theorem j11_ok : run lfOK j11 B5_47_R.cL10 = true := run_sp B5_47_S7.ok j12_ok
def j10 : Tree Lf := .sp 2 (mil 7861) j11 B5_47_S10.t
theorem j10_ok : run lfOK j10 B5_47_R.cR9 = true := run_sp j11_ok B5_47_S10.ok
def j9 : Tree Lf := .sp 3 (mil 100951) B5_47_S6.t j10
theorem j9_ok : run lfOK j9 B5_47_R.cL8 = true := run_sp B5_47_S6.ok j10_ok
def j8 : Tree Lf := .sp 2 (mil 16650) j9 B5_47_S11.t
theorem j8_ok : run lfOK j8 B5_47_R.cL7 = true := run_sp j9_ok B5_47_S11.ok
def j7 : Tree Lf := .sp 3 (mil 201903) j8 B5_47_S12.t
theorem j7_ok : run lfOK j7 B5_47_R.cR1 = true := run_sp j8_ok B5_47_S12.ok
def j1 : Tree Lf := .sp 2 (mil (-928)) j2 j7
theorem j1_ok : run lfOK j1 B5_47_R.k0 = true := run_sp j2_ok j7_ok

theorem rect : DHK4.Rect (1 / 2 + (50000 : ℕ) / 1000000) (1 / 2 + (70000 : ℕ) / 1000000) ((586000 : ℕ) / 1000000) ((592000 : ℕ) / 1000000) :=
  tile_sound B5_47_R.r0 j1 B5_47_R.root_ok j1_ok

end DHK4.Cover.Cov.B5_47
