module

public import DHK4.Shoulder.CoverFloor
public import DHK4.Cover.Dual
public import DHK4.Cover.Moment2

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- `highT_le` read at the profile of mass exactly `r`. -/
theorem highT_r_le (hF : W.FailsStrict (cExt : ℝ)) (v : Fin k) (r : ℝ)
    (hv : ¬ W.deg v < 1 / 2) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hgap : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2) (hx : degH W v ≤ r) :
    0 < degL W v ∧
    highT W v ≤ eps W / 2 - FVal * (1 - r) ^ 2 + (r - degH W v) / degL W v * GVal W := by
  have hd := degH_add_degL W v
  have hB : 0 < degL W v := by linarith
  have h := div_mul_cancel₀ (r - degH W v) hB.ne'
  have hT := highT_le W v r ((r - degH W v) / degL W v) hF (by linarith) hr hr2 hgap
    (div_nonneg (by linarith) hB.le) ((div_le_one hB).mpr (by linarith))
    (by rw [h]; linarith) (by rw [h]; linarith)
  rw [h, show degH W v + (r - degH W v) = r by ring] at hT
  exact ⟨hB, hT⟩

/-- The largest high excess `b`, with the root inequality at every high vertex. -/
theorem root_bounds (hF : W.FailsStrict (cExt : ℝ)) (hl : 1 / 2 < W.lam) (hl1 : W.lam < 1)
    (he : 2 * FVal < eps W) :
    ∃ b : ℝ, 0 < b ∧ b + (eps W / 2 + FVal / 4) / b ≤ 1 / 2 - GVal W / W.lam ∧
      eps W + GVal W ≤ tVal W * b ∧
      ∀ v, ¬ W.deg v < 1 / 2 → W.deg v - 1 / 2 ≤ b ∧
        eps W / 2 + FVal / 4 + (W.deg v - 1 / 2) / degL W v * GVal W ≤
          (tVal W - degH W v) * b := by
  have hFp : 0 < FVal := Scaled.F_pos
  have hG := GVal_nonneg W
  have hZ := eps_add_G_eq_Z W
  have ht : 0 < tVal W := by unfold tVal; linarith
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
  have hall : ∀ v, ¬ W.deg v < 1 / 2 → W.deg v - 1 / 2 ≤ W.deg y - 1 / 2 ∧
      eps W / 2 + FVal / 4 + (W.deg v - 1 / 2) / degL W v * GVal W ≤
        (tVal W - degH W v) * (W.deg y - 1 / 2) := by
    intro v hv
    refine ⟨hyb v, ?_⟩
    have hdeg := degH_add_degL W v
    have hHt := degH_le_t W v
    have hBpos : 0 < degL W v := by unfold tVal at hHt; linarith
    have hmiss := Z_sub_highT_le W v _ hyb
    obtain ⟨r, hr, hr2, hgap⟩ := exists_gap_radius (eps W) he
    have hfB : (1 / 2 - degH W v) / degL W v * degL W v = 1 / 2 - degH W v :=
      div_mul_cancel₀ _ hBpos.ne'
    have hT := highT_le W v r ((1 / 2 - degH W v) / degL W v) hF (by linarith) hr hr2 hgap
      (div_nonneg (by unfold tVal at hHt; linarith) hBpos.le)
      ((div_le_one hBpos).mpr (by linarith)) (by rw [hfB]; linarith) (by rw [hfB]; linarith)
    rw [hfB] at hT
    have hfrac : (1 / 2 - degH W v) / degL W v = 1 - (W.deg v - 1 / 2) / degL W v := by
      field_simp
      linarith
    rw [hfrac] at hT
    linarith
  refine ⟨W.deg y - 1 / 2, hb, ?_, hcap, hall⟩
  have hyh : ¬ W.deg y < 1 / 2 := by linarith
  have hdeg := degH_add_degL W y
  have hBl := degL_le_lam W y
  have hHt := degH_le_t W y
  have hBpos : 0 < degL W y := by unfold tVal at hHt; linarith
  have h1 := (hall y hyh).2
  have hlam : (W.deg y - 1 / 2) / W.lam ≤ (W.deg y - 1 / 2) / degL W y :=
    div_le_div_of_nonneg_left hb.le hBpos hBl
  have hlamG := mul_le_mul_of_nonneg_right hlam hG
  set b := W.deg y - 1 / 2 with hbdef
  have hm : (tVal W - degH W y) * b ≤ (1 / 2 - b) * b :=
    mul_le_mul_of_nonneg_right (by unfold tVal; linarith) hb.le
  have key : eps W / 2 + FVal / 4 ≤ (1 / 2 - GVal W / W.lam - b) * b := by
    have : b / W.lam * GVal W = GVal W / W.lam * b := by ring
    linarith
  have := (div_le_iff₀ hb).mpr key
  linarith

/-- The clique bound for the high side. -/
theorem w_clique : W.wMass ≤ tVal W ^ 2 / 3 := by
  have := clique_bound W (hi_nn W)
  rwa [hi_edges, hi_sum] at this

theorem D_formula (hl : 1 / 2 < W.lam) :
    DVal W = aVal W * tVal W + 2 * W.wMass - eps W - GVal W := by
  have ha : aVal W ≠ 0 := by unfold aVal; linarith
  have h := (coord W hl).2.1
  unfold WCoord QCoord CVal at h
  rw [h]
  unfold tVal
  field_simp
  unfold aVal
  ring

theorem D_nn (hl : 1 / 2 < W.lam) : 0 ≤ DVal W := by
  rw [DVal_eq_low W hl]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (lo_nn W v) (missDelta_nn W v)

theorem u_formula (hl : 1 / 2 < W.lam) :
    W.uMass = W.wMass + aVal W / 2 - eps W / 2 - GVal W := by
  have ha : aVal W ≠ 0 := by unfold aVal; linarith
  rw [(coord W hl).1]
  unfold WCoord QCoord CVal
  field_simp
  ring

/-- The sign inequality at one weighted graph: multipliers `α β p`, one mass `r`, one cover
floor `s`. The test polynomial is `Ψ₁ · t · B` with `B = 1/2 - x + Y`. -/
theorem sign_refute (hF : W.FailsStrict (cExt : ℝ)) (hl : 1 / 2 < W.lam)
    (he : 2 * FVal < eps W) (α β p r s H1 : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hp : 0 ≤ p)
    (hr : 0 < r) (hr2 : r < 1 / 2)
    (hgap : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2)
    (hs : TauGe W (aVal W + s)) (hH : W.lam ≤ H1) (hH1 : H1 < 1)
    (hpt : ∀ v, ¬ W.deg v < 1 / 2 → degH W v ≤ r ∧
      ∀ x Y, x = degH W v → Y = W.deg v - 1 / 2 →
      0 < tVal W * (x * Y - α * x - β * Y) + (2 * α * W.wMass + β * (eps W + GVal W)) ∧
      0 < (tVal W * (x * Y - α * x - β * Y) + (2 * α * W.wMass + β * (eps W + GVal W))) *
            (1 / 2 - x + Y) -
          tVal W * (1 + p * Y * (2 * (x - Y) + (H1 - 1 / 2 - s))) *
            ((eps W / 2 - FVal * (1 - r) ^ 2) * (1 / 2 - x + Y) + GVal W * (r - x))) :
    False := by
  have hFp : 0 < FVal := Scaled.F_pos
  have hl1 : W.lam < 1 := lt_of_le_of_lt hH hH1
  have ht : 0 < tVal W := by unfold tVal; linarith
  have hG := GVal_nonneg W
  let B : Bounds :=
    { l := W.lam, h1 := H1, e := eps W, E := eps W, g0 := 0, G_lo := GVal W, G_hi := GVal W,
      W_hi := WCoord W, w_lo := W.wMass, U := W.uMass, u_lo := W.uMass, D_hi := DVal W,
      j0 := 0, X := tVal W, s := s }
  have hB : InBounds W B :=
    { h_lo := le_rfl, h_hi := hH, h_half := hl, h_lt_one := hH1, e_lo := le_rfl,
      e_hi := le_rfl, G_lo := le_rfl, G_hi := le_rfl, W_hi := le_rfl, w_lo := le_rfl,
      u_hi := le_rfl, u_lo := le_rfl, D_hi := le_rfl,
      tx_lo := fun v _ => sub_nonneg.mpr (degH_le_t W v),
      x_hi := fun v _ => degH_le_t W v, tau_lo := hs }
  have hK : 0 ≤ eps W / 2 - FVal * (1 - r) ^ 2 := by
    have : (1 - r) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  refine sign_leaf_false W B α β p ((2 * α * W.wMass + β * ZVal W) / tVal W)
    (fun v => eps W / 2 - FVal * (1 - r) ^ 2 + (r - degH W v) / degL W v * GVal W) id
    hF hB hα hβ hp (fun a b h => h) le_rfl ?_ ?_ ?_
  · intro v hv
    obtain ⟨hx, -⟩ := hpt v hv
    have := (highT_r_le W hF v r hv hr hr2 hgap hx).1
    exact add_nonneg hK (mul_nonneg (div_nonneg (by linarith) this.le) hG)
  · intro v hv
    exact (highT_r_le W hF v r hv hr hr2 hgap (hpt v hv).1).2
  · intro v hv
    obtain ⟨hx, h⟩ := hpt v hv
    obtain ⟨h0, h1⟩ := h _ _ rfl rfl
    have hBp := (highT_r_le W hF v r hv hr hr2 hgap hx).1
    have hBe : 1 / 2 - degH W v + (W.deg v - 1 / 2) = degL W v := by
      linarith [degH_add_degL W v]
    rw [hBe] at h1
    rw [← eps_add_G_eq_Z W]
    dsimp only [id, B]
    set x := degH W v
    set Y := W.deg v - 1 / 2
    set L := degL W v
    set K := eps W / 2 - FVal * (1 - r) ^ 2
    have e0 : x * Y - α * x - β * Y + (2 * α * W.wMass + β * (eps W + GVal W)) / tVal W =
        (tVal W * (x * Y - α * x - β * Y) + (2 * α * W.wMass + β * (eps W + GVal W))) /
          tVal W := by field_simp
    have h0' := div_pos h0 ht
    refine ⟨by rw [e0]; exact h0', ?_⟩
    have h1' := div_pos h1 (mul_pos ht hBp)
    convert h1' using 1
    field_simp
    ring

end DHK4.Shoulder
