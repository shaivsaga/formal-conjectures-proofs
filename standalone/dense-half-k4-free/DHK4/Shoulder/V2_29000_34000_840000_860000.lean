module

public import DHK4.Shoulder.V2P_29000_34000_840000_860000_0

@[expose] public section

namespace DHK4.Shoulder

theorem g_29000_34000_840000_860000 : Rect (1 / 2 + val 29000) (1 / 2 + val 34000) (val 840000) (val 860000) :=
  rect_of_check2 p_29000_34000_840000_860000_0 _ _ _ _ (by decide +kernel) h_29000_34000_840000_860000_0

end DHK4.Shoulder
