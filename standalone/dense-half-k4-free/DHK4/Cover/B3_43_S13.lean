module

public import DHK4.Cover.B3_43_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_43_S13

def t1 : Tree Lf := .lf (.sg ⟨(.b (19747/250000)), .triv, (-30625), false, 175625, 321657, 3279100, 30625, 770647, 390825, 395482, 26578, 30590064375, 39695, 40000, 40625,
 ⟨68750739920, 15753943994, 120766783232, [.fl (-30625) 0, .fl 0 390825]⟩,
 ⟨38415739920, 15753943994, 99998034056, [.fl (-30625) 0, .fl 0 390825]⟩,
 ⟨68438239920, 16066443994, 120980685137, [.fl (-30625) 0, .fl 0 390825]⟩,
 ⟨38103239920, 16066443994, 100211935961, [.fl (-30625) 0, .fl 0 390825]⟩⟩)
theorem t1_ok : run lfOK t1 B3_43_R.cL14 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_43_R.cL14 = true := t1_ok

end DHK4.Cover.Cov.B3_43_S13
