module

public import DHK4.Shoulder.Strip_24000
public import DHK4.Shoulder.Strip_29000
public import DHK4.Shoulder.Strip_34000
public import DHK4.Shoulder.Strip_39000
public import DHK4.Shoulder.Strip_44000
public import DHK4.Shoulder.Strip_49000
public import DHK4.Shoulder.Strip_54000
public import DHK4.Shoulder.Strip_59000
public import DHK4.Shoulder.Strip_64000
public import DHK4.Shoulder.Strip_69000
public import DHK4.Shoulder.Strip_74000
public import DHK4.Shoulder.Strip_79000
public import DHK4.Shoulder.Strip_84000
public import DHK4.Shoulder.Strip_89000
public import DHK4.Shoulder.Strip_94000
public import DHK4.Shoulder.Strip_99000
public import DHK4.Shoulder.Strip_104000
public import DHK4.Shoulder.Strip_109000
public import DHK4.Shoulder.Strip_114000
public import DHK4.Shoulder.RectCap

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Shoulder

/-- The shoulder region of `FinalJoin.lean`, with no hypotheses. -/
theorem hShoulder : DHK4.Rect (131 / 250) mThmHLoQ (31 / 50) (24 / 25) := by
  have c114000 : Rect (614000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_114000.joinM (rect_top.mono (by norm_num) le_rfl le_rfl le_rfl)
  have c109000 : Rect (609000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_109000.joinM (c114000)
  have c104000 : Rect (604000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_104000.joinM (c109000)
  have c99000 : Rect (599000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_99000.joinM (c104000)
  have c94000 : Rect (594000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_94000.joinM (c99000)
  have c89000 : Rect (589000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_89000.joinM (c94000)
  have c84000 : Rect (584000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_84000.joinM (c89000)
  have c79000 : Rect (579000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_79000.joinM (c84000)
  have c74000 : Rect (574000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_74000.joinM (c79000)
  have c69000 : Rect (569000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_69000.joinM (c74000)
  have c64000 : Rect (564000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_64000.joinM (c69000)
  have c59000 : Rect (559000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_59000.joinM (c64000)
  have c54000 : Rect (554000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_54000.joinM (c59000)
  have c49000 : Rect (549000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_49000.joinM (c54000)
  have c44000 : Rect (544000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_44000.joinM (c49000)
  have c39000 : Rect (539000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_39000.joinM (c44000)
  have c34000 : Rect (534000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_34000.joinM (c39000)
  have c29000 : Rect (529000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_29000.joinM (c34000)
  have c24000 : Rect (524000 / 1000000) mThmHLoQ (31 / 50) (24 / 25) :=
    strip_24000.joinM (c29000)
  exact c24000.mono (by norm_num) le_rfl le_rfl le_rfl

end DHK4.Shoulder
