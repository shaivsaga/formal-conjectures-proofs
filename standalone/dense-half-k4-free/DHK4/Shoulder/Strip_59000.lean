module

public import DHK4.Shoulder.Glue
public import DHK4.Shoulder.Grid10
public import DHK4.Shoulder.Grid11
public import DHK4.Shoulder.GridB_59000_64000_660000_680000
public import DHK4.Shoulder.RectCap
public import DHK4.Shoulder.V4_59000_61500_620000_630000
public import DHK4.Shoulder.V4_59000_61500_630000_640000
public import DHK4.Shoulder.V4_59000_61500_640000_650000
public import DHK4.Shoulder.V4_59000_61500_650000_660000
public import DHK4.Shoulder.V4_61500_64000_620000_630000
public import DHK4.Shoulder.V4_61500_64000_630000_640000
public import DHK4.Shoulder.V4_61500_64000_640000_650000
public import DHK4.Shoulder.V4_61500_64000_650000_660000

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Shoulder

theorem strip_59000 : Rect (559000 / 1000000) (564000 / 1000000) (31 / 50) (24 / 25) := by
  have b0 : Rect (559000 / 1000000) (564000 / 1000000) (620000 / 1000000) (640000 / 1000000) :=
    (((((q_59000_61500_620000_630000).joinL q_59000_61500_630000_640000)).joinM ((q_61500_64000_620000_630000).joinL q_61500_64000_630000_640000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b1 : Rect (559000 / 1000000) (564000 / 1000000) (640000 / 1000000) (660000 / 1000000) :=
    (((((q_59000_61500_640000_650000).joinL q_59000_61500_650000_660000)).joinM ((q_61500_64000_640000_650000).joinL q_61500_64000_650000_660000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b2 : Rect (559000 / 1000000) (564000 / 1000000) (660000 / 1000000) (680000 / 1000000) :=
    (g_59000_64000_660000_680000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b3 : Rect (559000 / 1000000) (564000 / 1000000) (680000 / 1000000) (700000 / 1000000) :=
    (g_59000_64000_680000_700000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b4 : Rect (559000 / 1000000) (564000 / 1000000) (700000 / 1000000) (720000 / 1000000) :=
    (g_59000_64000_700000_720000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b5 : Rect (559000 / 1000000) (564000 / 1000000) (720000 / 1000000) (740000 / 1000000) :=
    (g_59000_64000_720000_740000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b6 : Rect (559000 / 1000000) (564000 / 1000000) (740000 / 1000000) (760000 / 1000000) :=
    (g_59000_64000_740000_760000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b7 : Rect (559000 / 1000000) (564000 / 1000000) (760000 / 1000000) (780000 / 1000000) :=
    (g_59000_64000_760000_780000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b8 : Rect (559000 / 1000000) (564000 / 1000000) (780000 / 1000000) (800000 / 1000000) :=
    (g_59000_64000_780000_800000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b9 : Rect (559000 / 1000000) (564000 / 1000000) (800000 / 1000000) (820000 / 1000000) :=
    (g_59000_64000_800000_820000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b10 : Rect (559000 / 1000000) (564000 / 1000000) (820000 / 1000000) (840000 / 1000000) :=
    (g_59000_64000_820000_840000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b11 : Rect (559000 / 1000000) (564000 / 1000000) (840000 / 1000000) (860000 / 1000000) :=
    (g_59000_64000_840000_860000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b12 : Rect (559000 / 1000000) (564000 / 1000000) (860000 / 1000000) (880000 / 1000000) :=
    (g_59000_64000_860000_880000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b13 : Rect (559000 / 1000000) (564000 / 1000000) (880000 / 1000000) (960000 / 1000000) :=
    rect_of_corner _ _ _ _ (by norm_num) (by decide +kernel)
  exact (b0.joinL (b1.joinL (b2.joinL (b3.joinL (b4.joinL (b5.joinL (b6.joinL (b7.joinL (b8.joinL (b9.joinL (b10.joinL (b11.joinL (b12.joinL b13))))))))))))).mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DHK4.Shoulder
