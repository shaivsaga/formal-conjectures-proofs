module

public import DHK4.Shoulder.V2P_39000_44000_800000_820000_0

@[expose] public section

namespace DHK4.Shoulder

def c_39000_44000_800000_820000 : Cert2 :=
  (.sG 30500 (.sG 15250 p_39000_44000_800000_820000_0 p_39000_44000_800000_820000_1)
  p_39000_44000_800000_820000_2)

theorem g_39000_44000_800000_820000 : Rect (1 / 2 + val 39000) (1 / 2 + val 44000) (val 800000) (val 820000) :=
  rect_of_check2 c_39000_44000_800000_820000 _ _ _ _ (by decide +kernel)
    (chk2_sG (chk2_sG h_39000_44000_800000_820000_0 h_39000_44000_800000_820000_1)
  h_39000_44000_800000_820000_2)

end DHK4.Shoulder
