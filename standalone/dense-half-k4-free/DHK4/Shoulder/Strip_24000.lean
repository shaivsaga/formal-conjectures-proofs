module

public import DHK4.Shoulder.Glue
public import DHK4.Shoulder.Grid26
public import DHK4.Shoulder.RectCap
public import DHK4.Shoulder.V2_24000_29000_760000_780000
public import DHK4.Shoulder.V2_24000_29000_780000_800000
public import DHK4.Shoulder.V2_24000_29000_800000_820000
public import DHK4.Shoulder.V2_24000_29000_820000_840000
public import DHK4.Shoulder.V2_24000_29000_840000_860000
public import DHK4.Shoulder.V2_24000_29000_860000_880000
public import DHK4.Shoulder.V4_24000_26500_620000_630000
public import DHK4.Shoulder.V4_24000_26500_630000_640000
public import DHK4.Shoulder.V4_24000_26500_640000_650000
public import DHK4.Shoulder.V4_24000_26500_650000_660000
public import DHK4.Shoulder.V4_24000_26500_660000_670000
public import DHK4.Shoulder.V4_24000_26500_670000_680000
public import DHK4.Shoulder.V4_24000_26500_680000_690000
public import DHK4.Shoulder.V4_24000_26500_690000_700000
public import DHK4.Shoulder.V4_24000_26500_700000_710000
public import DHK4.Shoulder.V4_24000_26500_710000_720000
public import DHK4.Shoulder.V4_24000_26500_720000_730000
public import DHK4.Shoulder.V4_24000_26500_730000_740000
public import DHK4.Shoulder.V4_24000_26500_740000_750000
public import DHK4.Shoulder.V4_24000_26500_750000_760000
public import DHK4.Shoulder.V4_26500_29000_620000_630000
public import DHK4.Shoulder.V4_26500_29000_630000_640000
public import DHK4.Shoulder.V4_26500_29000_640000_650000
public import DHK4.Shoulder.V4_26500_29000_650000_660000
public import DHK4.Shoulder.V4_26500_29000_660000_670000
public import DHK4.Shoulder.V4_26500_29000_670000_680000
public import DHK4.Shoulder.V4_26500_29000_680000_690000
public import DHK4.Shoulder.V4_26500_29000_690000_700000
public import DHK4.Shoulder.V4_26500_29000_700000_710000
public import DHK4.Shoulder.V4_26500_29000_710000_720000
public import DHK4.Shoulder.V4_26500_29000_720000_730000
public import DHK4.Shoulder.V4_26500_29000_730000_740000
public import DHK4.Shoulder.V4_26500_29000_740000_750000
public import DHK4.Shoulder.V4_26500_29000_750000_760000

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Shoulder

theorem strip_24000 : Rect (524000 / 1000000) (529000 / 1000000) (31 / 50) (24 / 25) := by
  have b0 : Rect (524000 / 1000000) (529000 / 1000000) (620000 / 1000000) (640000 / 1000000) :=
    (((((q_24000_26500_620000_630000).joinL q_24000_26500_630000_640000)).joinM ((q_26500_29000_620000_630000).joinL q_26500_29000_630000_640000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b1 : Rect (524000 / 1000000) (529000 / 1000000) (640000 / 1000000) (660000 / 1000000) :=
    (((((q_24000_26500_640000_650000).joinL q_24000_26500_650000_660000)).joinM ((q_26500_29000_640000_650000).joinL q_26500_29000_650000_660000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b2 : Rect (524000 / 1000000) (529000 / 1000000) (660000 / 1000000) (680000 / 1000000) :=
    (((((q_24000_26500_660000_670000).joinL q_24000_26500_670000_680000)).joinM ((q_26500_29000_660000_670000).joinL q_26500_29000_670000_680000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b3 : Rect (524000 / 1000000) (529000 / 1000000) (680000 / 1000000) (700000 / 1000000) :=
    (((((q_24000_26500_680000_690000).joinL q_24000_26500_690000_700000)).joinM ((q_26500_29000_680000_690000).joinL q_26500_29000_690000_700000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b4 : Rect (524000 / 1000000) (529000 / 1000000) (700000 / 1000000) (720000 / 1000000) :=
    (((((q_24000_26500_700000_710000).joinL q_24000_26500_710000_720000)).joinM ((q_26500_29000_700000_710000).joinL q_26500_29000_710000_720000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b5 : Rect (524000 / 1000000) (529000 / 1000000) (720000 / 1000000) (740000 / 1000000) :=
    (((((q_24000_26500_720000_730000).joinL q_24000_26500_730000_740000)).joinM ((q_26500_29000_720000_730000).joinL q_26500_29000_730000_740000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b6 : Rect (524000 / 1000000) (529000 / 1000000) (740000 / 1000000) (760000 / 1000000) :=
    (((((q_24000_26500_740000_750000).joinL q_24000_26500_750000_760000)).joinM ((q_26500_29000_740000_750000).joinL q_26500_29000_750000_760000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b7 : Rect (524000 / 1000000) (529000 / 1000000) (760000 / 1000000) (780000 / 1000000) :=
    (g_24000_29000_760000_780000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b8 : Rect (524000 / 1000000) (529000 / 1000000) (780000 / 1000000) (800000 / 1000000) :=
    (g_24000_29000_780000_800000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b9 : Rect (524000 / 1000000) (529000 / 1000000) (800000 / 1000000) (820000 / 1000000) :=
    (g_24000_29000_800000_820000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b10 : Rect (524000 / 1000000) (529000 / 1000000) (820000 / 1000000) (840000 / 1000000) :=
    (g_24000_29000_820000_840000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b11 : Rect (524000 / 1000000) (529000 / 1000000) (840000 / 1000000) (860000 / 1000000) :=
    (g_24000_29000_840000_860000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b12 : Rect (524000 / 1000000) (529000 / 1000000) (860000 / 1000000) (880000 / 1000000) :=
    (g_24000_29000_860000_880000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b13 : Rect (524000 / 1000000) (529000 / 1000000) (880000 / 1000000) (900000 / 1000000) :=
    (g_24000_29000_880000_900000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b14 : Rect (524000 / 1000000) (529000 / 1000000) (900000 / 1000000) (920000 / 1000000) :=
    (g_24000_29000_900000_920000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b15 : Rect (524000 / 1000000) (529000 / 1000000) (920000 / 1000000) (940000 / 1000000) :=
    (g_24000_29000_920000_940000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b16 : Rect (524000 / 1000000) (529000 / 1000000) (940000 / 1000000) (960000 / 1000000) :=
    (g_24000_29000_940000_960000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  exact (b0.joinL (b1.joinL (b2.joinL (b3.joinL (b4.joinL (b5.joinL (b6.joinL (b7.joinL (b8.joinL (b9.joinL (b10.joinL (b11.joinL (b12.joinL (b13.joinL (b14.joinL (b15.joinL b16)))))))))))))))).mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DHK4.Shoulder
