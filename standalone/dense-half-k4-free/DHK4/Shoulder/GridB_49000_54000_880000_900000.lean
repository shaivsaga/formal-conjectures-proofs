module

public import DHK4.Shoulder.Piece_49000_54000_880000_900000_0

@[expose] public section

namespace DHK4.Shoulder

def c_49000_54000_880000_900000 : Cert :=
  p_49000_54000_880000_900000_0

theorem g_49000_54000_880000_900000 : Rect (1 / 2 + val 49000) (1 / 2 + val 54000) (val 880000) (val 900000) :=
  rect_of_check c_49000_54000_880000_900000 _ _ _ _ (by decide +kernel)
    h_49000_54000_880000_900000_0

end DHK4.Shoulder
