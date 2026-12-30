module

public import BSharpCap.TheoremLClosed
public import DHK4.E0Ends
public import DHK4.Defs
public import DHK4.Profile.BandTop
public import DHK4.Profile.BandRect

/-!
# Final join for DenseHalfK4Free

The six COVER hypotheses are the exact six uncovered boxes recorded in
`c8_moment/COVER_BOXES.md`.  The shoulder hypothesis is the exact target
rectangle for the remaining shoulder range.  Once those hypotheses are
replaced by their checked certificates, this file performs only guillotine
joins and the upstream bridge.
-/

@[expose] public section

namespace DHK4

open DenseHalfK4Free

/-- COVER box `[.514,.519] × [.570,.6128]`, after the two PROFILE side pieces. -/
def CoverBox1 : Prop := Rect (57 / 100) (383 / 625) (257 / 500) (519 / 1000)
/-- COVER box `[.519,.528] × [.550,.6128]`. -/
def CoverBox2 : Prop := Rect (11 / 20) (383 / 625) (519 / 1000) (66 / 125)
/-- COVER box `[.528,.542] × [.540,.6128]`. -/
def CoverBox3 : Prop := Rect (27 / 50) (383 / 625) (66 / 125) (271 / 500)
/-- COVER box `[.542,.554] × [.535,.6128]`. -/
def CoverBox4 : Prop := Rect (107 / 200) (383 / 625) (271 / 500) (277 / 500)
/-- COVER box `[.554,.594] × [.524,mThmHLoQ]`. -/
def CoverBox5 : Prop := Rect (131 / 250) mThmHLoQ (277 / 500) (297 / 500)
/-- COVER box `[.594,.620] × [.524,.6103]`. -/
def CoverBox6 : Prop := Rect (131 / 250) (6103 / 10000) (297 / 500) (31 / 50)

/-- The middle range through the six COVER boxes and PROFILE side rectangles. -/
theorem middle_cover_join
    (hCover1 : CoverBox1)
    (hCover2 : CoverBox2)
    (hCover3 : CoverBox3)
    (hCover4 : CoverBox4)
    (hCover5 : CoverBox5)
    (hCover6 : CoverBox6) :
    Rect (131 / 250) mThmHLoQ (257 / 500) (31 / 50) := by
  have sA1 : Rect (131 / 250) (11 / 20) (257 / 500) (519 / 1000) :=
    Profile.sparse_a_rect.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sB1 : Rect (11 / 20) (57 / 100) (257 / 500) (519 / 1000) :=
    Profile.sparse_b_rect.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have dA1 : Rect (383 / 625) mThmHLoQ (257 / 500) (519 / 1000) :=
    Profile.dense_a_rect.mono (by norm_num) (by norm_num [mThmHLoQ]) (by norm_num) (by norm_num)
  have h1 : Rect (131 / 250) mThmHLoQ (257 / 500) (519 / 1000) := by
    exact (((sA1.joinM sB1).joinM (show Rect (57 / 100) (383 / 625) (257 / 500) (519 / 1000) from by simpa [CoverBox1] using hCover1)).joinM dA1)
  have dA2 : Rect (383 / 625) mThmHLoQ (519 / 1000) (66 / 125) :=
    Profile.dense_a_rect.mono (by norm_num) (by norm_num [mThmHLoQ]) (by norm_num) (by norm_num)
  have h2 : Rect (131 / 250) mThmHLoQ (519 / 1000) (66 / 125) := by
    exact (Profile.sparse_a_rect.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)).joinM
      (show Rect (11 / 20) (383 / 625) (519 / 1000) (66 / 125) from by simpa [CoverBox2] using hCover2) |>.joinM dA2
  have dA3 : Rect (383 / 625) mThmHLoQ (66 / 125) (271 / 500) :=
    Profile.dense_a_rect.mono (by norm_num) (by norm_num [mThmHLoQ]) (by norm_num) (by norm_num)
  have h3 : Rect (131 / 250) mThmHLoQ (66 / 125) (271 / 500) := by
    exact (Profile.sparse_c_rect.joinM
      (show Rect (27 / 50) (383 / 625) (66 / 125) (271 / 500) from by simpa [CoverBox3] using hCover3)).joinM dA3
  have dA4 : Rect (383 / 625) mThmHLoQ (271 / 500) (277 / 500) :=
    Profile.dense_a_rect.mono (by norm_num) (by norm_num [mThmHLoQ]) (by norm_num) (by norm_num)
  have h4 : Rect (131 / 250) mThmHLoQ (271 / 500) (277 / 500) := by
    exact (Profile.sparse_d_rect.joinM
      (show Rect (107 / 200) (383 / 625) (271 / 500) (277 / 500) from by simpa [CoverBox4] using hCover4)).joinM dA4
  have h5 : Rect (131 / 250) mThmHLoQ (277 / 500) (297 / 500) := by
    simpa [CoverBox5] using hCover5
  have h6 : Rect (131 / 250) mThmHLoQ (297 / 500) (31 / 50) := by
    exact (show Rect (131 / 250) (6103 / 10000) (297 / 500) (31 / 50) from by simpa [CoverBox6] using hCover6).joinM Profile.dense_b_rect
  exact (((((h1.joinL h2).joinL h3).joinL h4).joinL h5).joinL h6)

/-- The full open rectangle, including E0 at both ends. -/
theorem full_open_rect
    (hCover1 : CoverBox1)
    (hCover2 : CoverBox2)
    (hCover3 : CoverBox3)
    (hCover4 : CoverBox4)
    (hCover5 : CoverBox5)
    (hCover6 : CoverBox6)
    (hShoulder : Rect (131 / 250) mThmHLoQ (31 / 50) (24 / 25)) :
    OpenSlabExcluded := by
  have hMiddle : Rect (131 / 250) mThmHLoQ (175 / 1024) (31 / 50) := by
    exact Profile.profile_band.joinL (middle_cover_join hCover1 hCover2 hCover3 hCover4 hCover5 hCover6)
  have hTop : Rect (131 / 250) mThmHLoQ (24 / 25) 1 := by
    exact E0.e0_top.mono (by norm_num) (by norm_num [mThmHLoQ]) (by norm_num) (by norm_num)
  exact (E0.e0_low.joinL (hMiddle.joinL (hShoulder.joinL hTop)))

/-- Final theorem with the exact upstream `425/6498` conclusion. -/
theorem k4_free_balanced_bipartition_final
    (hCover1 : CoverBox1)
    (hCover2 : CoverBox2)
    (hCover3 : CoverBox3)
    (hCover4 : CoverBox4)
    (hCover5 : CoverBox5)
    (hCover6 : CoverBox6)
    (hShoulder : Rect (131 / 250) mThmHLoQ (31 / 50) (24 / 25))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
  have hOpen := full_open_rect hCover1 hCover2 hCover3 hCover4 hCover5 hCover6 hShoulder
  have hSlab : DenseHalfK4Free.SlabExcluded (131 / 250) DenseHalfK4Free.mThmHLo := by
    intro k W hF hd h0 h1
    exact hOpen k W hF h0 h1 (by simpa using W.lam_nonneg) (by simpa using W.lam_le_one)
  exact DenseHalfK4Free.k4_free_balanced_bipartition_of_exclusion
    (DenseHalfK4Free.Cap.exclusion_iff_middle'.mpr hSlab) ε hε

end DHK4
