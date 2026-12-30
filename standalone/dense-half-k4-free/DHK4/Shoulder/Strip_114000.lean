module

public import DHK4.Shoulder.Glue
public import DHK4.Shoulder.Grid00
public import DHK4.Shoulder.RectCap

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Shoulder

theorem strip_114000 : Rect (614000 / 1000000) (615000 / 1000000) (31 / 50) (24 / 25) := by
  have b0 : Rect (614000 / 1000000) (615000 / 1000000) (620000 / 1000000) (640000 / 1000000) :=
    (g_114000_115000_620000_640000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b1 : Rect (614000 / 1000000) (615000 / 1000000) (640000 / 1000000) (960000 / 1000000) :=
    rect_of_corner _ _ _ _ (by norm_num) (by decide +kernel)
  exact (b0.joinL b1).mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DHK4.Shoulder
