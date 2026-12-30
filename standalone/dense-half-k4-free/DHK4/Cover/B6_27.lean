module

public import DHK4.Cover.B6_27_R
public import DHK4.Cover.B6_27_S0
public import DHK4.Cover.B6_27_S1
public import DHK4.Cover.B6_27_S2
public import DHK4.Cover.B6_27_S3
public import DHK4.Cover.B6_27_S4
public import DHK4.Cover.B6_27_S5
public import DHK4.Cover.B6_27_S6
public import DHK4.Cover.B6_27_S7
public import DHK4.Cover.B6_27_S8
public import DHK4.Cover.B6_27_S9
public import DHK4.Cover.B6_27_S10
public import DHK4.Cover.B6_27_S11
public import DHK4.Cover.B6_27_S12
public import DHK4.Cover.B6_27_S13
public import DHK4.Cover.B6_27_S14
public import DHK4.Cover.B6_27_S15
public import DHK4.Cover.B6_27_S16

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_27

def j10 : Tree Lf := .sp 1 (mil 46500) B6_27_S2.t B6_27_S3.t
theorem j10_ok : run lfOK j10 B6_27_R.cL9 = true := run_sp B6_27_S2.ok B6_27_S3.ok
def j9 : Tree Lf := .sp 2 (mil (-805)) j10 B6_27_S4.t
theorem j9_ok : run lfOK j9 B6_27_R.cL8 = true := run_sp j10_ok B6_27_S4.ok
def j8 : Tree Lf := .sp 3 (mil 204792) j9 B6_27_S5.t
theorem j8_ok : run lfOK j8 B6_27_R.cL7 = true := run_sp j9_ok B6_27_S5.ok
def j7 : Tree Lf := .sp 2 (mil 1661) j8 B6_27_S6.t
theorem j7_ok : run lfOK j7 B6_27_R.cL6 = true := run_sp j8_ok B6_27_S6.ok
def j6 : Tree Lf := .sp 3 (mil 227547) j7 B6_27_S7.t
theorem j6_ok : run lfOK j6 B6_27_R.cL5 = true := run_sp j7_ok B6_27_S7.ok
def j5 : Tree Lf := .sp 2 (mil 6593) j6 B6_27_S8.t
theorem j5_ok : run lfOK j5 B6_27_R.cL4 = true := run_sp j6_ok B6_27_S8.ok
def j4 : Tree Lf := .sp 3 (mil 273057) j5 B6_27_S9.t
theorem j4_ok : run lfOK j4 B6_27_R.cL3 = true := run_sp j5_ok B6_27_S9.ok
def j16 : Tree Lf := .sp 2 (mil 33721) B6_27_S13.t B6_27_S14.t
theorem j16_ok : run lfOK j16 B6_27_R.cR15 = true := run_sp B6_27_S13.ok B6_27_S14.ok
def j15 : Tree Lf := .sp 3 (mil 204792) B6_27_S12.t j16
theorem j15_ok : run lfOK j15 B6_27_R.cR14 = true := run_sp B6_27_S12.ok j16_ok
def j14 : Tree Lf := .sp 2 (mil 31255) B6_27_S11.t j15
theorem j14_ok : run lfOK j14 B6_27_R.cL13 = true := run_sp B6_27_S11.ok j15_ok
def j13 : Tree Lf := .sp 3 (mil 227547) j14 B6_27_S15.t
theorem j13_ok : run lfOK j13 B6_27_R.cR12 = true := run_sp j14_ok B6_27_S15.ok
def j12 : Tree Lf := .sp 2 (mil 26323) B6_27_S10.t j13
theorem j12_ok : run lfOK j12 B6_27_R.cL11 = true := run_sp B6_27_S10.ok j13_ok
def j11 : Tree Lf := .sp 3 (mil 273057) j12 B6_27_S16.t
theorem j11_ok : run lfOK j11 B6_27_R.cR3 = true := run_sp j12_ok B6_27_S16.ok
def j3 : Tree Lf := .sp 2 (mil 16458) j4 j11
theorem j3_ok : run lfOK j3 B6_27_R.cR2 = true := run_sp j4_ok j11_ok
def j2 : Tree Lf := .sp 3 (mil 182038) B6_27_S1.t j3
theorem j2_ok : run lfOK j2 B6_27_R.cR1 = true := run_sp B6_27_S1.ok j3_ok
def j1 : Tree Lf := .sp 2 (mil (-3271)) B6_27_S0.t j2
theorem j1_ok : run lfOK j1 B6_27_R.k0 = true := run_sp B6_27_S0.ok j2_ok

theorem rect : DHK4.Rect (1 / 2 + (43000 : ℕ) / 1000000) (1 / 2 + (50000 : ℕ) / 1000000) ((612000 : ℕ) / 1000000) ((620000 : ℕ) / 1000000) :=
  tile_sound B6_27_R.r0 j1 B6_27_R.root_ok j1_ok

end DHK4.Cover.Cov.B6_27
