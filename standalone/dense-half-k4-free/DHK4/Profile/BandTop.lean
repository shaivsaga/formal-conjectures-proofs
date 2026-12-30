module

public import DHK4.Profile.BandRect

/-! # The PROFILE band as one rectangle, with no hypotheses -/

@[expose] public section

namespace DHK4.Profile

/-- `λ ∈ [175/1024, 1/2]` on the full density slab. -/
theorem profile_low : DHK4.Rect (131 / 250) mThmHLoQ (175 / 1024) (1 / 2) :=
  low_rect.mono (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- `λ ∈ [175/1024, .514]`: as far as PROFILE goes at full height without COVER. -/
theorem profile_band : DHK4.Rect (131 / 250) mThmHLoQ (175 / 1024) (257 / 500) :=
  profile_low.joinL (above_rect.mono (by norm_num) le_rfl (by norm_num) (by norm_num))

end DHK4.Profile
