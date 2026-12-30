module

public import DHK4.Shoulder.CoverFloor
public import DHK4.Cover.HalfAvg

/-! # Upper bounds for the high degree at a high root, UPPER_PROOF section 1 -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free DHK4.Cover.Parts DHK4.Shoulder
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- The high excess missed by `v` pays for the neighbourhood half at `v`. -/
theorem missed_excess (hF : W.FailsStrict (cExt : ℝ)) (hl : 1 / 2 < W.lam) (he : 2 * FVal < eps W) {b : ℝ}
    (hb : ∀ u, W.deg u - 1 / 2 ≤ b) {v : Fin k} (hv : ¬ W.deg v < 1 / 2) :
    eps W / 2 + FVal / 4 + (W.deg v - 1 / 2) / degL W v * GVal W ≤ (tVal W - degH W v) * b := by
  have hZ := eps_add_G_eq_Z W
  have hv' := not_lt.mp hv
  have hdeg := degH_add_degL W v
  have hmiss := Z_sub_highT_le W v b hb
  have hHt := degH_le_t W v
  have hBpos : 0 < degL W v := by unfold tVal at hHt; linarith
  obtain ⟨r, hr, hr2, hgap⟩ := exists_gap_radius (eps W) he
  have hfB : (1 / 2 - degH W v) / degL W v * degL W v = 1 / 2 - degH W v := div_mul_cancel₀ _ hBpos.ne'
  have hT := highT_le W v r ((1 / 2 - degH W v) / degL W v) hF hv' hr hr2 hgap
    (div_nonneg (by unfold tVal at hHt; linarith) hBpos.le)
    ((div_le_one hBpos).mpr (by linarith)) (by rw [hfB]; linarith) (by rw [hfB]; linarith)
  rw [hfB] at hT
  have hfrac : (1 / 2 - degH W v) / degL W v = 1 - (W.deg v - 1 / 2) / degL W v := by
    field_simp; linarith
  rw [hfrac] at hT
  linarith

theorem root_degree : RootDegreeSpec := by
  intro k W e h1 Gm hF hl hlh h11 he heε hGm hGG
  have hFp : 0 < FVal := Scaled.F_pos
  have hε : 2 * FVal < eps W := by linarith
  have hG := GVal_nonneg W
  have ht : 0 < tVal W := by unfold tVal; linarith
  constructor
  · have hZ := eps_add_G_eq_Z W
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      by_contra h
      rw [not_nonempty_iff] at h
      have := W.w_sum
      simp at this
    obtain ⟨y, -, hy⟩ := Finset.exists_max_image Finset.univ W.deg hne
    have hyb : ∀ u, W.deg u - 1 / 2 ≤ W.deg y - 1 / 2 := fun u => by
      linarith [hy u (Finset.mem_univ u)]
    have hcap := high_excess_le W (W.deg y - 1 / 2) fun u _ => hyb u
    rw [← hZ] at hcap
    have hb : 0 < W.deg y - 1 / 2 := by
      by_contra h
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (not_lt.mp h))]
    refine ⟨W.deg y - 1 / 2, hb, ?_, fun v hv => ?_⟩
    · have h := missed_excess W hF hl hε hyb (v := y) (by linarith)
      have hBl := degL_le_lam W y
      have hdeg := degH_add_degL W y
      have hBpos : 0 < degL W y := by
        have := degH_le_t W y; unfold tVal at this; linarith
      set b := W.deg y - 1 / 2 with hbdef
      have g1 : b * (Gm / h1) ≤ b / degL W y * GVal W := by
        have g2 : Gm / h1 ≤ GVal W / degL W y := div_le_div₀ hG hGG hBpos (hBl.trans hlh)
        have := mul_le_mul_of_nonneg_left g2 hb.le
        calc b * (Gm / h1) ≤ b * (GVal W / degL W y) := this
          _ = _ := by ring
      have g3 : (tVal W - degH W y) * b ≤ (1 / 2 - b) * b :=
        mul_le_mul_of_nonneg_right (by unfold tVal; linarith) hb.le
      have g4 : (e / 2 + FVal / 4) / b ≤ 1 / 2 - Gm / h1 - b := by
        rw [div_le_iff₀ hb]; linarith
      linarith
    · have h := missed_excess W hF hl hε hyb hv
      have hB : 0 ≤ degL W v := by rw [← lo_nb]; exact nb_nonneg W.G (lo_nn W) v
      have := mul_nonneg (div_nonneg (by linarith [not_lt.mp hv] : 0 ≤ W.deg v - 1 / 2) hB) hG
      rw [div_le_iff₀ hb]; linarith
  · intro j hj hj3 hc v hv
    by_contra hcon
    push Not at hcon
    have hv' := not_lt.mp hv
    have hdeg := degH_add_degL W v
    have hHt := degH_le_t W v
    have hBpos : 0 < degL W v := by unfold tVal at hHt; linarith
    obtain ⟨f, hf⟩ : ∃ f, f = (1 / 2 - degH W v) / degL W v := ⟨_, rfl⟩
    have hf0 : 0 ≤ f := hf ▸ div_nonneg (by unfold tVal at hHt; linarith) hBpos.le
    have hf1 : f ≤ 1 := hf ▸ (div_le_one hBpos).mpr (by linarith)
    have hfB : f * degL W v = 1 / 2 - degH W v := hf ▸ div_mul_cancel₀ _ hBpos.ne'
    -- the neighbourhood half and its complement, split into high and low parts
    let PH : Fin k → ℝ := fun u => if W.G.Adj v u then hi W u else 0
    let PL : Fin k → ℝ := fun u => if W.G.Adj v u then f * lo W u else 0
    have PH0 : ∀ u, 0 ≤ PH u ∧ PH u ≤ hi W u := fun u => by
      have := hi_nn W u
      simp only [PH]; split_ifs
      · exact ⟨this, le_rfl⟩
      · exact ⟨le_rfl, this⟩
    have PL0 : ∀ u, 0 ≤ PL u ∧ PL u ≤ lo W u := fun u => by
      have := lo_nn W u
      simp only [PL]; split_ifs
      · exact ⟨mul_nonneg hf0 this, mul_le_of_le_one_left this hf1⟩
      · exact ⟨le_rfl, this⟩
    have mH : ∑ u, PH u = degH W v := by rw [← hi_nb]; rfl
    have mL : ∑ u, PL u = 1 / 2 - degH W v := by
      have : ∑ u, PL u = nb W.G (fun u => f * lo W u) v := rfl
      rw [this, nb_smul, lo_nb, hfB]
    have hm : ∑ u, (PH u + PL u) = 1 / 2 := by rw [Finset.sum_add_distrib, mH, mL]; ring
    have cost1 : ee W.G (fun u => PH u + PL u) ≤ 1 / 16 := by
      have := mantel W.G (x := fun u => PH u + PL u) (fun u => add_nonneg (PH0 u).1 (PL0 u).1)
        (W.triFree_nbhd v fun u hu => by
          by_contra ha
          exact hu (by simp only [PH, PL, ha, ite_false, add_zero]))
      rw [hm] at this; linarith
    have cost2 : ee W.G (fun u => (hi W u - PH u) + (lo W u - PL u)) < (cExt : ℝ) := by
      have h := high_half_avg_gen W (fun u => hi W u - PH u) (fun u => lo W u - PL u) (tVal W - degH W v)
        (fun u => ⟨sub_nonneg.mpr (PH0 u).2, by linarith [split W u, lo_nn W u, (PH0 u).1]⟩)
        (fun u hu => by
          have e : hi W u = 0 := by unfold hi; exact ite_eq_left hu
          have := PH0 u; rw [e] at this ⊢; linarith)
        (fun u => ⟨sub_nonneg.mpr (PL0 u).2, by linarith [split W u, hi_nn W u, (PL0 u).1]⟩)
        (fun u hu => by
          have e : lo W u = 0 := by unfold lo; exact ite_eq_right hu
          have := PL0 u; rw [e] at this ⊢; linarith)
        (by rw [Finset.sum_sub_distrib, hi_sum, mH])
        (by rw [Finset.sum_sub_distrib, lo_sum, mL]; unfold tVal; ring) (by linarith)
      have h2 : ee W.G (fun u => lo W u - PL u) ≤ W.uMass := by
        rw [← lo_edges]; unfold ee
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by norm_num)
        exact mul_le_mul (by linarith [(PL0 u).1]) (nb_mono W.G (fun z => by linarith [(PL0 z).1]) u)
          (nb_nonneg W.G (fun z => sub_nonneg.mpr (PL0 z).2) u) (lo_nn W u)
      set q := tVal W - degH W v with hq
      have h3 : 0 ≤ (j - q) * (1 / 2 - 3 / 4 * (j + q)) := mul_nonneg (by linarith) (by linarith)
      linarith
    obtain ⟨M, hM, hfail⟩ := hF
    have h := hfail.profile (x := fun u => PH u + PL u) (fun u => add_nonneg (PH0 u).1 (PL0 u).1)
      (fun u => by linarith [split W u, (PH0 u).2, (PL0 u).2]) hm
    have e2 : (fun u => W.w u - (PH u + PL u)) = fun u => (hi W u - PH u) + (lo W u - PL u) :=
      funext fun u => by rw [← split W u]; ring
    rw [e2] at h
    have hc16 : (1 : ℝ) / 16 < (cExt : ℝ) := by norm_num [cExt]
    exact absurd h (not_le.mpr ((max_lt (lt_of_le_of_lt cost1 hc16) cost2).trans hM))

end DHK4.Cover
