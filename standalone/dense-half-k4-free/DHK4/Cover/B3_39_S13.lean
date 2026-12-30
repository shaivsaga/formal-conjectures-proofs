module

public import DHK4.Cover.B3_39_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_39_S13

def t1 : Tree Lf := .lf (.sg ⟨(.b (39821/500000)), .triv, (-29750), false, 174750, 321438, 3308300, 29750, 788085, 391046, 397881, 27259, 30340528750, 38500, 40625, 41250,
 ⟨68274239920, 16100077654, 120626988618, [.fl (-29750) 0, .fl 0 391046]⟩,
 ⟨38197239920, 16100077654, 100087100418, [.fl (-29750) 0, .fl 0 391046]⟩,
 ⟨67961739920, 16412577654, 120840423450, [.fl (-29750) 0, .fl 0 391046]⟩,
 ⟨37884739920, 16412577654, 100300535250, [.fl (-29750) 0, .fl 0 391046]⟩⟩)
theorem t1_ok : run lfOK t1 B3_39_R.cL14 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_39_R.cL14 = true := t1_ok

end DHK4.Cover.Cov.B3_39_S13
