module

public import DHK4.Shoulder.Glue

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Shoulder

def p_49000_54000_880000_900000_0 : Cert :=
  (.dL 437339 [24059, 26702, 27032])

theorem h_49000_54000_880000_900000_0 : check p_49000_54000_880000_900000_0
    (rootCell 49000 54000 880000 900000) = true := by
  decide +kernel

end DHK4.Shoulder
