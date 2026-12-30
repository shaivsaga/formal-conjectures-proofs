module

public import DHK4.Cover.B3_39_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_39_S14

def t1 : Tree Lf := .lf (.sg ⟨(.a (29121/500000)), .q, 11665, false, 133335, 311084, 4688800, 29750, 591063, 412446, 412446, 27597, 39518124250, 66860, 40625, 41250,
 ⟨38197239920, 16301406192, 87390078914, [.fl (-29750) 0, .fl 0 206223, .fl 206223 412446]⟩,
 ⟨23158239920, 16301406192, 77450634030, [.fl (-29750) 0, .fl 0 206223, .fl 206223 412446]⟩,
 ⟨37884739920, 16613906192, 87596638690, [.fl (-29750) 0, .fl 0 206223, .fl 206223 412446]⟩,
 ⟨22845739920, 16613906192, 77657193806, [.fl (-29750) 0, .fl 0 206223, .fl 206223 412446]⟩⟩)
theorem t1_ok : run lfOK t1 B3_39_R.cL16 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_39_R.cL16 = true := t1_ok

end DHK4.Cover.Cov.B3_39_S14
