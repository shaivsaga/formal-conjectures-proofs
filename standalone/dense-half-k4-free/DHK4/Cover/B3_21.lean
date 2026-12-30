module

public import DHK4.Cover.B3_21_R
public import DHK4.Cover.B3_21_S0
public import DHK4.Cover.B3_21_S1

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_21

def j1 : Tree Lf := .sp 3 (mil 389613) B3_21_S0.t B3_21_S1.t
theorem j1_ok : run lfOK j1 B3_21_R.k0 = true := run_sp B3_21_S0.ok B3_21_S1.ok

theorem rect : DHK4.Rect (1 / 2 + (40000 : ℕ) / 1000000) (1 / 2 + (41250 : ℕ) / 1000000) ((529750 : ℕ) / 1000000) ((530187 : ℕ) / 1000000) :=
  hyb_sound B3_21_R.r0 8577 36828 B3_21_R.p0 j1 B3_21_R.root_ok j1_ok

end DHK4.Cover.Cov.B3_21
