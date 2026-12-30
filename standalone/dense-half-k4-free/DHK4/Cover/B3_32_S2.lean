module

public import DHK4.Cover.B3_32_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_32_S2

def t1 : Tree Lf := .lf (.sg ⟨(.a (57247/1000000)), .q, 12075, false, 132925, 310982, 4702500, 31500, 571724, 412128, 412128, 27590, 40120306000, 70175, 40000, 41250,
 ⟨38500739920, 15984563193, 86993253165, [.fl (-31500) 0, .fl 0 206064, .fl 206064 412128]⟩,
 ⟨23293739920, 15984563193, 76917747347, [.fl (-31500) 0, .fl 0 206064, .fl 206064 412128]⟩,
 ⟨37875739920, 16609563193, 87407170207, [.fl (-31500) 0, .fl 0 412128]⟩,
 ⟨22668739920, 16609563193, 77331975371, [.fl (-31500) 0, .fl 0 206064, .fl 206064 412128]⟩⟩)
theorem t1_ok : run lfOK t1 B3_32_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_32_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B3_32_S2
