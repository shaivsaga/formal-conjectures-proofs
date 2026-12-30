module

public import DHK4.Shoulder.V2P_24000_29000_860000_880000_0

@[expose] public section

namespace DHK4.Shoulder

theorem g_24000_29000_860000_880000 : Rect (1 / 2 + val 24000) (1 / 2 + val 29000) (val 860000) (val 880000) :=
  rect_of_check2 p_24000_29000_860000_880000_0 _ _ _ _ (by decide +kernel) h_24000_29000_860000_880000_0

end DHK4.Shoulder
