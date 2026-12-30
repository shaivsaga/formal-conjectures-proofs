module

public import DHK4.Cover.B3_33_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_33_S11

def t1 : Tree Lf := .lf (.sg ⟨(.a (34983/500000)), .u, 15049, false, 129425, 310840, 4801600, 28875, 806613, 401597, 429692, 40498, 55391950375, 68673, 52500, 53750,
 ⟨34614739920, 22470919249, 94963577190, [.fl (-28875) 0, .fl 0 401597]⟩,
 ⟨7053739920, 22470919249, 76796222550, [.fl (-28875) 0, .fl 0 401597]⟩,
 ⟨33989739920, 23095919249, 95375440190, [.fl (-28875) 0, .fl 0 401597]⟩,
 ⟨6428739920, 23095919249, 77208085550, [.fl (-28875) 0, .fl 0 401597]⟩⟩)
theorem t1_ok : run lfOK t1 B3_33_R.cR3 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_33_R.cR3 = true := t1_ok

end DHK4.Cover.Cov.B3_33_S11
