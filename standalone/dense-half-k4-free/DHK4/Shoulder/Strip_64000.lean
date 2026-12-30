module

public import DHK4.Shoulder.Glue
public import DHK4.Shoulder.Grid07
public import DHK4.Shoulder.Grid09
public import DHK4.Shoulder.GridB_64000_69000_640000_660000
public import DHK4.Shoulder.RectCap
public import DHK4.Shoulder.V4_64000_66500_620000_630000
public import DHK4.Shoulder.V4_64000_66500_630000_640000
public import DHK4.Shoulder.V4_66500_69000_620000_630000
public import DHK4.Shoulder.V4_66500_69000_630000_640000

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Shoulder

theorem strip_64000 : Rect (564000 / 1000000) (569000 / 1000000) (31 / 50) (24 / 25) := by
  have b0 : Rect (564000 / 1000000) (569000 / 1000000) (620000 / 1000000) (640000 / 1000000) :=
    (((((q_64000_66500_620000_630000).joinL q_64000_66500_630000_640000)).joinM ((q_66500_69000_620000_630000).joinL q_66500_69000_630000_640000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b1 : Rect (564000 / 1000000) (569000 / 1000000) (640000 / 1000000) (660000 / 1000000) :=
    (g_64000_69000_640000_660000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b2 : Rect (564000 / 1000000) (569000 / 1000000) (660000 / 1000000) (680000 / 1000000) :=
    (g_64000_69000_660000_680000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b3 : Rect (564000 / 1000000) (569000 / 1000000) (680000 / 1000000) (700000 / 1000000) :=
    (g_64000_69000_680000_700000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b4 : Rect (564000 / 1000000) (569000 / 1000000) (700000 / 1000000) (720000 / 1000000) :=
    (g_64000_69000_700000_720000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b5 : Rect (564000 / 1000000) (569000 / 1000000) (720000 / 1000000) (740000 / 1000000) :=
    (g_64000_69000_720000_740000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b6 : Rect (564000 / 1000000) (569000 / 1000000) (740000 / 1000000) (760000 / 1000000) :=
    (g_64000_69000_740000_760000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b7 : Rect (564000 / 1000000) (569000 / 1000000) (760000 / 1000000) (780000 / 1000000) :=
    (g_64000_69000_760000_780000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b8 : Rect (564000 / 1000000) (569000 / 1000000) (780000 / 1000000) (800000 / 1000000) :=
    (g_64000_69000_780000_800000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b9 : Rect (564000 / 1000000) (569000 / 1000000) (800000 / 1000000) (820000 / 1000000) :=
    (g_64000_69000_800000_820000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b10 : Rect (564000 / 1000000) (569000 / 1000000) (820000 / 1000000) (840000 / 1000000) :=
    (g_64000_69000_820000_840000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b11 : Rect (564000 / 1000000) (569000 / 1000000) (840000 / 1000000) (860000 / 1000000) :=
    (g_64000_69000_840000_860000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b12 : Rect (564000 / 1000000) (569000 / 1000000) (860000 / 1000000) (960000 / 1000000) :=
    rect_of_corner _ _ _ _ (by norm_num) (by decide +kernel)
  exact (b0.joinL (b1.joinL (b2.joinL (b3.joinL (b4.joinL (b5.joinL (b6.joinL (b7.joinL (b8.joinL (b9.joinL (b10.joinL (b11.joinL b12)))))))))))).mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DHK4.Shoulder
