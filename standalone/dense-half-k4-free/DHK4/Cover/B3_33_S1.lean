module

public import DHK4.Cover.B3_33_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_33_S1

def t1 : Tree Lf := .lf (.sg ⟨(.b (3453/40000)), .triv, (-28875), false, 173875, 321219, 3337500, 28875, 806613, 385238, 429692, 40498, 27830950375, 34504, 52500, 53750,
 ⟨62174739920, 22470919249, 124318361795, [.fl (-28875) 0, .fl 0 385238]⟩,
 ⟨34614739920, 22470919249, 105545038559, [.fl (-28875) 0, .fl 0 385238]⟩,
 ⟨61549739920, 23095919249, 124743976970, [.fl (-28875) 0, .fl 0 385238]⟩,
 ⟨33989739920, 23095919249, 105970653734, [.fl (-28875) 0, .fl 0 385238]⟩⟩)
theorem t1_ok : run lfOK t1 B3_33_R.cL2 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_33_R.cL2 = true := t1_ok

end DHK4.Cover.Cov.B3_33_S1
