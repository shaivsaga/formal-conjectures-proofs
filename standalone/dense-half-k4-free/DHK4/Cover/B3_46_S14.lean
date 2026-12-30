module

public import DHK4.Cover.B3_46_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_46_S14

def t1 : Tree Lf := .lf (.sg ⟨(.a (68609/1000000)), .q, 37331, false, 108235, 297059, 7439000, 29750, 510191, 403391, 427451, 39196, 41262182250, 80876, 50000, 52500,
 ⟨21358739920, 21191161437, 73726865432, [.fl (-29750) 0, .fl 0 403391]⟩,
 ⟨14320739920, 21191161437, 69297418683, [.fl (-29750) 0, .fl 0 403391]⟩,
 ⟨20108739920, 22441161437, 74513774723, [.fl (-29750) 0, .fl 0 403391]⟩,
 ⟨13070739920, 22441161437, 70084327974, [.fl (-29750) 0, .fl 0 403391]⟩⟩)
theorem t1_ok : run lfOK t1 B3_46_R.cL17 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_46_R.cL17 = true := t1_ok

end DHK4.Cover.Cov.B3_46_S14
