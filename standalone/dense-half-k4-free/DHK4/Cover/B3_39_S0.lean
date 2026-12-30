module

public import DHK4.Cover.B3_39_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_39_S0

def t1 : Tree Lf := .lf (.sg ⟨(.b (28147/250000)), .triv, (-29750), false, 166942, 298860, 3308300, 29750, 394042, 358100, 397881, 27259, 18617749500, 47249, 40625, 41250,
 ⟨68274239920, 16100077654, 106109127190, [.fl (-29750) 0, .fl 0 179050, .fl 179050 358100]⟩,
 ⟨38197239920, 16100077654, 86994041590, [.fl (-29750) 0, .fl 0 179050, .fl 179050 268575, .fl 268575 313337, .fl 313337 358100]⟩,
 ⟨67961739920, 16412577654, 106307570230, [.fl (-29750) 0, .fl 0 179050, .fl 179050 358100]⟩,
 ⟨37884739920, 16412577654, 87192783490, [.fl (-29750) 0, .fl 0 179050, .fl 179050 268575, .fl 268575 313337, .fl 313337 358100]⟩⟩)
theorem t1_ok : run lfOK t1 B3_39_R.cL2 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_39_R.cL2 = true := t1_ok

end DHK4.Cover.Cov.B3_39_S0
