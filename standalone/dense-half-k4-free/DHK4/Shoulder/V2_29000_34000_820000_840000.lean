module

public import DHK4.Shoulder.V2P_29000_34000_820000_840000_0

@[expose] public section

namespace DHK4.Shoulder

def c_29000_34000_820000_840000 : Cert2 :=
  (.sG 30500 p_29000_34000_820000_840000_0 p_29000_34000_820000_840000_1)

theorem g_29000_34000_820000_840000 : Rect (1 / 2 + val 29000) (1 / 2 + val 34000) (val 820000) (val 840000) :=
  rect_of_check2 c_29000_34000_820000_840000 _ _ _ _ (by decide +kernel)
    (chk2_sG h_29000_34000_820000_840000_0 h_29000_34000_820000_840000_1)

end DHK4.Shoulder
