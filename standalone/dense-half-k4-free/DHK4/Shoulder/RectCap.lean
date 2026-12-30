module

public import DHK4.Shoulder.RootCap
public import DHK4.GlobalBlueprint

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover

/-- No failing graph above the root curve: `eps ≥ (1 - lam) / 4` and `eps` beyond the
larger root of `b (1/2 - b) = eps / 2 + F / 4` times `1 - lam`. -/
theorem root_curve {k : ℕ} (W : WeightedK4Free k) (hF : W.FailsStrict (cExt : ℝ))
    (hl : 1 / 2 < W.lam) (hl1 : W.lam < 1) (he : 2 * FVal < eps W)
    (hq : tVal W / 4 ≤ eps W)
    (hc : eps W / tVal W * (1 / 2 - eps W / tVal W) < eps W / 2 + FVal / 4) : False := by
  obtain ⟨b, hb, h1, h2⟩ := root_cap W hF hl hl1 he
  have ht : 0 < tVal W := by unfold tVal; linarith
  have hG := GVal_nonneg W
  have hGl : 0 ≤ GVal W / W.lam := div_nonneg hG (by linarith)
  have hpb : eps W / tVal W ≤ b := (div_le_iff₀ ht).mpr (by linarith)
  have hp : 1 / 4 ≤ eps W / tVal W := (le_div_iff₀ ht).mpr (by linarith)
  have h3 : (eps W / 2 + FVal / 4) / b ≤ 1 / 2 - b := by linarith
  have h4 := (div_le_iff₀ hb).mp h3
  nlinarith [mul_nonneg (sub_nonneg.mpr hpb) (by linarith : 0 ≤ b + eps W / tVal W - 1 / 2)]

/-- The rational corner test: closing the corner `(m0, h0)` closes everything above and right. -/
def cornerOK (m0 h0 : ℚ) : Bool :=
  decide (1 / 2 < h0) && decide (h0 < 1) && decide (2 * (4 * cExt - 1 / 4) < m0 - 1 / 2) &&
  decide ((1 - h0) / 4 ≤ m0 - 1 / 2) &&
  decide ((m0 - 1 / 2) * ((1 - h0) / 2 - (m0 - 1 / 2)) <
    ((m0 - 1 / 2) / 2 + (4 * cExt - 1 / 4) / 4) * (1 - h0) ^ 2)

theorem rect_of_corner (m0 m1 h0 h1 : ℚ) (hh : h1 < 1) (hc : cornerOK m0 h0 = true) :
    Rect m0 m1 h0 h1 := by
  simp only [cornerOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  have d1 := (Rat.cast_lt (K := ℝ)).mpr c1
  have d2 := (Rat.cast_lt (K := ℝ)).mpr c2
  have d3 := (Rat.cast_lt (K := ℝ)).mpr c3
  have d4 := (Rat.cast_le (K := ℝ)).mpr c4
  have d5 := (Rat.cast_lt (K := ℝ)).mpr c5
  push_cast at d1 d2 d3 d4 d5
  have d6 : (h1 : ℝ) < 1 := by exact_mod_cast hh
  intro k W hF a1 _ a3 a4
  have hepsm : (m0 : ℝ) - 1 / 2 ≤ eps W := by unfold eps; linarith
  have ht : 0 < tVal W := by unfold tVal; linarith
  have htT : tVal W ≤ 1 - h0 := by unfold tVal; linarith
  have hT : (0 : ℝ) < 1 - h0 := by linarith
  have hp : ((m0 : ℝ) - 1 / 2) / (1 - h0) ≤ eps W / tVal W :=
    div_le_div₀ (by linarith) hepsm ht htT
  have hp4 : 1 / 4 ≤ ((m0 : ℝ) - 1 / 2) / (1 - h0) := (le_div_iff₀ hT).mpr (by linarith)
  have hpc : ((m0 : ℝ) - 1 / 2) / (1 - h0) * (1 / 2 - ((m0 : ℝ) - 1 / 2) / (1 - h0)) <
      (m0 - 1 / 2) / 2 + FVal / 4 := by
    have : ((m0 : ℝ) - 1 / 2) / (1 - h0) * (1 / 2 - ((m0 : ℝ) - 1 / 2) / (1 - h0)) =
        ((m0 : ℝ) - 1 / 2) * ((1 - h0) / 2 - (m0 - 1 / 2)) / (1 - h0) ^ 2 := by
      field_simp
    rw [this]
    exact (div_lt_iff₀ (by positivity)).mpr d5
  refine root_curve W hF (by linarith) (by linarith) ?_ ?_ ?_
  · unfold FVal; linarith
  · linarith
  · have h := mul_nonneg (sub_nonneg.mpr hp)
      (by linarith : 0 ≤ eps W / tVal W + ((m0 : ℝ) - 1 / 2) / (1 - h0) - 1 / 2)
    generalize eps W / tVal W = p at h ⊢
    generalize ((m0 : ℝ) - 1 / 2) / (1 - h0) = p0 at h hpc
    have h' : p * (1 / 2 - p) ≤ p0 * (1 / 2 - p0) := by linear_combination h
    linarith

/-- The staircase: `(m, h)` is the rectangle `[m/1000, (m+1)/1000] × [h/10000, 24/25]`. -/
def stair : List (ℕ × ℕ) :=
  [ (524, 9488), (525, 9465), (526, 9442), (527, 9419), (528, 9396), (529, 9373), (530, 9350),
    (531, 9327), (532, 9303), (533, 9279), (534, 9256), (535, 9232), (536, 9207), (537, 9183),
    (538, 9159), (539, 9134), (540, 9110), (541, 9085), (542, 9060), (543, 9035), (544, 9009),
    (545, 8984), (546, 8958), (547, 8932), (548, 8906), (549, 8880), (550, 8854), (551, 8827),
    (552, 8800), (553, 8773), (554, 8746), (555, 8719), (556, 8691), (557, 8664), (558, 8636),
    (559, 8607), (560, 8579), (561, 8550), (562, 8521), (563, 8492), (564, 8462), (565, 8433),
    (566, 8403), (567, 8372), (568, 8342), (569, 8311), (570, 8280), (571, 8248), (572, 8217),
    (573, 8184), (574, 8152), (575, 8119), (576, 8086), (577, 8052), (578, 8018), (579, 7984),
    (580, 7949), (581, 7914), (582, 7878), (583, 7842), (584, 7805), (585, 7768), (586, 7730),
    (587, 7692), (588, 7653), (589, 7614), (590, 7573), (591, 7533), (592, 7491), (593, 7449),
    (594, 7405), (595, 7361), (596, 7317), (597, 7271), (598, 7224), (599, 7176), (600, 7127),
    (601, 7076), (602, 7024), (603, 6971), (604, 6916), (605, 6859), (606, 6800), (607, 6739),
    (608, 6675), (609, 6609), (610, 6539), (611, 6465), (612, 6387), (613, 6303), (614, 6212) ]

theorem stair_ok : ∀ r ∈ stair, cornerOK ((r.1 : ℚ) / 1000) ((r.2 : ℚ) / 10000) = true := by
  decide +kernel

theorem stair_rect (r : ℕ × ℕ) (hr : r ∈ stair) :
    Rect ((r.1 : ℚ) / 1000) (((r.1 : ℚ) + 1) / 1000) ((r.2 : ℚ) / 10000) (24 / 25) :=
  rect_of_corner _ _ _ _ (by norm_num) (stair_ok r hr)

/-- The whole top end of the density range is closed. -/
theorem rect_top : Rect (123 / 200) mThmHLoQ (31 / 50) (24 / 25) :=
  rect_of_corner _ _ _ _ (by norm_num) (by decide +kernel)

end DHK4.Shoulder
