module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

/-! COVER tile, low mass [554000, 560000], excess density [110000, 129901], in units 10⁻⁶. Written by `emit.py`. -/

namespace DHK4.Cover.Cov.B5_03

def r0 : Root := ⟨554000, 560000, 110000, 129901, 5693, 11000, (-29129), 4712, 516678⟩
def k0 : Cell := r0.cell
def t1 : Tree Lf := .sp 3 (mil 258339) (.lf (.sc (.sum (.a (99657/500000)) .d (2449/50000))))
 (.lf (.sg ⟨(.a (99657/500000)), .triv, (-60000), false, 205000, 329000, 2300000, 60000, 516678, 246686, 475383, 117710, 35712680000, 69120, 110000, 129901,
 ⟨39533739920, 51802195099, 158435008000, [.fl (-60000) 0, .fl 0 246686]⟩,
 ⟨5692739920, 51802195099, 133471475000, [.fl (-60000) 0, .fl 0 246686]⟩,
 ⟨29583239920, 61752695099, 165774998000, [.fl (-60000) 0, .fl 0 246686]⟩,
 ⟨(-4257760080), 61752695099, 140811794000, [.fl (-60000) 0, .fl 0 246686]⟩⟩))
theorem t1_ok : run lfOK t1 k0 = true := by decide +kernel

theorem root_ok : r0.ok = true := by decide +kernel

theorem rect : DHK4.Rect (1 / 2 + (110000 : ℕ) / 1000000) (1 / 2 + (129901 : ℕ) / 1000000) ((554000 : ℕ) / 1000000) ((560000 : ℕ) / 1000000) :=
  tile_sound r0 t1 root_ok t1_ok

end DHK4.Cover.Cov.B5_03
