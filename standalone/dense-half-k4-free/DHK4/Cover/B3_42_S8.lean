module

public import DHK4.Cover.B3_42_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_42_S8

def t1 : Tree Lf := .lf (.sg ⟨(.a (14243/250000)), .q, 12355, false, 133427, 309902, 4741000, 33250, 559746, 411528, 411528, 28826, 40905554500, 73079, 40000, 42500,
 ⟨38488739920, 15976362457, 86896480293, [.fl (-33250) 0, .fl 0 205764, .fl 205764 411528]⟩,
 ⟨23110739920, 15976362457, 76724566947, [.fl (-33250) 0, .fl 0 205764, .fl 205764 411528]⟩,
 ⟨37238739920, 17226362457, 87723608731, [.fl (-33250) 0, .fl 0 411528]⟩,
 ⟨21860739920, 17226362457, 77551385483, [.fl (-33250) 0, .fl 0 205764, .fl 205764 411528]⟩⟩)
theorem t1_ok : run lfOK t1 B3_42_R.cL10 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_42_R.cL10 = true := t1_ok

end DHK4.Cover.Cov.B3_42_S8
