module

public import DHK4.Cover.B3_42_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_42_S7

def t1 : Tree Lf := .lf (.sg ⟨(.b (76013/1000000)), .triv, (-33250), false, 178250, 322313, 3191600, 33250, 746329, 392487, 402351, 28612, 31731439250, 42517, 40000, 42500,
 ⟨69243739920, 15849889704, 121884750651, [.fl (-33250) 0, .fl 0 392487]⟩,
 ⟨38488739920, 15849889704, 100726191453, [.fl (-33250) 0, .fl 0 392487]⟩,
 ⟨67993739920, 17099889704, 122744681735, [.fl (-33250) 0, .fl 0 392487]⟩,
 ⟨37238739920, 17099889704, 101586444850, [.fl (-33250) 0, .fl 0 392487]⟩⟩)
theorem t1_ok : run lfOK t1 B3_42_R.cL8 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_42_R.cL8 = true := t1_ok

end DHK4.Cover.Cov.B3_42_S7
