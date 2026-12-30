module

public import DHK4.Shoulder.Glue
public import DHK4.Shoulder.Grid17
public import DHK4.Shoulder.Grid20
public import DHK4.Shoulder.GridB_49000_54000_740000_760000
public import DHK4.Shoulder.GridB_49000_54000_760000_780000
public import DHK4.Shoulder.GridB_49000_54000_880000_900000
public import DHK4.Shoulder.RectCap
public import DHK4.Shoulder.V2_49000_54000_680000_700000
public import DHK4.Shoulder.V2_49000_54000_700000_720000
public import DHK4.Shoulder.V2_49000_54000_720000_740000
public import DHK4.Shoulder.V4_49000_51500_620000_630000
public import DHK4.Shoulder.V4_49000_51500_630000_640000
public import DHK4.Shoulder.V4_49000_51500_640000_650000
public import DHK4.Shoulder.V4_49000_51500_650000_660000
public import DHK4.Shoulder.V4_49000_51500_660000_670000
public import DHK4.Shoulder.V4_49000_51500_670000_680000
public import DHK4.Shoulder.V4_51500_54000_620000_630000
public import DHK4.Shoulder.V4_51500_54000_630000_640000
public import DHK4.Shoulder.V4_51500_54000_640000_650000
public import DHK4.Shoulder.V4_51500_54000_650000_660000
public import DHK4.Shoulder.V4_51500_54000_660000_670000
public import DHK4.Shoulder.V4_51500_54000_670000_680000

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Shoulder

theorem strip_49000 : Rect (549000 / 1000000) (554000 / 1000000) (31 / 50) (24 / 25) := by
  have b0 : Rect (549000 / 1000000) (554000 / 1000000) (620000 / 1000000) (640000 / 1000000) :=
    (((((q_49000_51500_620000_630000).joinL q_49000_51500_630000_640000)).joinM ((q_51500_54000_620000_630000).joinL q_51500_54000_630000_640000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b1 : Rect (549000 / 1000000) (554000 / 1000000) (640000 / 1000000) (660000 / 1000000) :=
    (((((q_49000_51500_640000_650000).joinL q_49000_51500_650000_660000)).joinM ((q_51500_54000_640000_650000).joinL q_51500_54000_650000_660000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b2 : Rect (549000 / 1000000) (554000 / 1000000) (660000 / 1000000) (680000 / 1000000) :=
    (((((q_49000_51500_660000_670000).joinL q_49000_51500_670000_680000)).joinM ((q_51500_54000_660000_670000).joinL q_51500_54000_670000_680000))).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b3 : Rect (549000 / 1000000) (554000 / 1000000) (680000 / 1000000) (700000 / 1000000) :=
    (g_49000_54000_680000_700000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b4 : Rect (549000 / 1000000) (554000 / 1000000) (700000 / 1000000) (720000 / 1000000) :=
    (g_49000_54000_700000_720000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b5 : Rect (549000 / 1000000) (554000 / 1000000) (720000 / 1000000) (740000 / 1000000) :=
    (g_49000_54000_720000_740000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b6 : Rect (549000 / 1000000) (554000 / 1000000) (740000 / 1000000) (760000 / 1000000) :=
    (g_49000_54000_740000_760000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b7 : Rect (549000 / 1000000) (554000 / 1000000) (760000 / 1000000) (780000 / 1000000) :=
    (g_49000_54000_760000_780000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b8 : Rect (549000 / 1000000) (554000 / 1000000) (780000 / 1000000) (800000 / 1000000) :=
    (g_49000_54000_780000_800000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b9 : Rect (549000 / 1000000) (554000 / 1000000) (800000 / 1000000) (820000 / 1000000) :=
    (g_49000_54000_800000_820000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b10 : Rect (549000 / 1000000) (554000 / 1000000) (820000 / 1000000) (840000 / 1000000) :=
    (g_49000_54000_820000_840000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b11 : Rect (549000 / 1000000) (554000 / 1000000) (840000 / 1000000) (860000 / 1000000) :=
    (g_49000_54000_840000_860000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b12 : Rect (549000 / 1000000) (554000 / 1000000) (860000 / 1000000) (880000 / 1000000) :=
    (g_49000_54000_860000_880000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b13 : Rect (549000 / 1000000) (554000 / 1000000) (880000 / 1000000) (900000 / 1000000) :=
    (g_49000_54000_880000_900000).mono (by norm_num [val]) (by norm_num [val])
      (by norm_num [val]) (by norm_num [val])
  have b14 : Rect (549000 / 1000000) (554000 / 1000000) (900000 / 1000000) (960000 / 1000000) :=
    rect_of_corner _ _ _ _ (by norm_num) (by decide +kernel)
  exact (b0.joinL (b1.joinL (b2.joinL (b3.joinL (b4.joinL (b5.joinL (b6.joinL (b7.joinL (b8.joinL (b9.joinL (b10.joinL (b11.joinL (b12.joinL (b13.joinL b14)))))))))))))).mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DHK4.Shoulder
