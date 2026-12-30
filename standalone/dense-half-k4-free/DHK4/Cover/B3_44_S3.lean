module

public import DHK4.Cover.B3_44_R

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_44_S3

def t1 : Tree Lf := .lf (.sg ⟨(.b (13321/200000)), .triv, (-42000), false, 187000, 324500, 2900000, 42000, 690579, 398395, 422501, 36581, 35429318000, 51304, 40000, 50000,
 ⟨70921739920, 16125017749, 125656294500, [.fl (-42000) 0, .fl 0 199197, .fl 199197 398395]⟩,
 ⟨38979739920, 16125017749, 103365416000, [.fl (-42000) 0, .fl 0 199197, .fl 199197 298796, .fl 298796 398395]⟩,
 ⟨65921739920, 21125017749, 129145643000, [.fl (-42000) 0, .fl 0 398395]⟩,
 ⟨33979739920, 21125017749, 106854764500, [.fl (-42000) 0, .fl 0 199197, .fl 199197 398395]⟩⟩)
theorem t1_ok : run lfOK t1 B3_44_R.cL4 = true := by decide +kernel
abbrev t : Tree Lf := t1
theorem ok : run lfOK t B3_44_R.cL4 = true := t1_ok

end DHK4.Cover.Cov.B3_44_S3
