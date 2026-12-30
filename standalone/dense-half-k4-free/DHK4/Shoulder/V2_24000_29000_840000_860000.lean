module

public import DHK4.Shoulder.V2P_24000_29000_840000_860000_0

@[expose] public section

namespace DHK4.Shoulder

def c_24000_29000_840000_860000 : Cert2 :=
  p_24000_29000_840000_860000_0

theorem g_24000_29000_840000_860000 : Rect (1 / 2 + val 24000) (1 / 2 + val 29000) (val 840000) (val 860000) :=
  rect_of_check2 c_24000_29000_840000_860000 _ _ _ _ (by decide +kernel)
    h_24000_29000_840000_860000_0

end DHK4.Shoulder
