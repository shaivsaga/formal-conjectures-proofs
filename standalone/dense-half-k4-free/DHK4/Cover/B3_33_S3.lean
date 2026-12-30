module

public import DHK4.Cover.B3_33_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_33_S3

def t1 : Tree Lf := .lf (.sg ⟨(.a (3623/50000)), .q, 36339, false, 107054, 296742, 7152600, 28875, 504132, 399103, 429692, 40498, 39766811500, 78882, 52500, 53750,
 ⟨20834739920, 22470919249, 74595315970, [.fl (-28875) 0, .fl 0 399103]⟩,
 ⟨13944739920, 22470919249, 70259618608, [.fl (-28875) 0, .fl 0 399103]⟩,
 ⟨20209739920, 23095919249, 74988499120, [.fl (-28875) 0, .fl 0 399103]⟩,
 ⟨13319739920, 23095919249, 70652801758, [.fl (-28875) 0, .fl 0 399103]⟩⟩)
theorem t1_ok : run lfOK t1 B3_33_R.cL6 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_33_R.cL6 = true := t1_ok

end DHK4.Cover.Cov.B3_33_S3
