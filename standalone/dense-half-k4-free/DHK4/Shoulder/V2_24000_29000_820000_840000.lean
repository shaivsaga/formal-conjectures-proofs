module

public import DHK4.Shoulder.V2P_24000_29000_820000_840000_0

@[expose] public section

namespace DHK4.Shoulder

def c_24000_29000_820000_840000 : Cert2 :=
  (.sG 33000 (.sG 16500 p_24000_29000_820000_840000_0 p_24000_29000_820000_840000_1)
  p_24000_29000_820000_840000_2)

theorem g_24000_29000_820000_840000 : Rect (1 / 2 + val 24000) (1 / 2 + val 29000) (val 820000) (val 840000) :=
  rect_of_check2 c_24000_29000_820000_840000 _ _ _ _ (by decide +kernel)
    (chk2_sG (chk2_sG h_24000_29000_820000_840000_0 h_24000_29000_820000_840000_1)
  h_24000_29000_820000_840000_2)

end DHK4.Shoulder
