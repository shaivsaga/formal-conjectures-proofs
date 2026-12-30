module

public import DHK4.Shoulder.Opt3

/-! Every option of a version-3 sign leaf really bounds `highT`: the unbalanced forms, and the
statement for all options. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} {W : WeightedK4Free k} {I : IC} {S : SP} {v : Fin k} {u w : ℝ}

theorem VF.unS (h : VF W I S v u w) (ph : ℤ) (bd e : Z1) :
    (S.unS ph bd e).ev u w = 1000000000000000000000000000000 *
      ((degH W v + (ph : ℝ) / 1000000 * degL W v) ^ 2 / 4 -
        (ph : ℝ) / 1000000 * degH W v * (bd.ev u w / 1000000) -
        ((ph : ℝ) / 1000000) ^ 2 * (e.ev u w / 1000000000000000000)) := by
  unfold SP.unS SP.mm
  rw [Z2.sub_ev, Z2.sub_ev, Z2.smul_ev, Z2.smul_ev, Z2.up_ev, Z1.smul_ev, Z2.mul_ev, Z2.mul_ev,
    h.mL, h.xL]
  push_cast; ring

theorem VF.deB (h : VF W I S v u w) : (SP.deB I S).ev u w = 12996 * 1000000000000000000 *
    (((I.e0 : ℝ) / 1000000 / 2 - FVal) * degL W v) := by
  unfold SP.deB; rw [Z1.smul_ev, h.BL, F_eq]; push_cast; ring

/-- An unbalanced option whose saving is at most the real one. -/
theorem VF.of_un (h : VF W I S v u w) (o : SP.OD) (h0 : 0 ≤ o.ph)
    (hm : degH W v + (o.ph : ℝ) / 1000000 * degL W v ≤ 1 / 2)
    (hg : 0 < (S.gapZ I o).ev u w) {σ : ℝ} (hσ : InnerCov W v σ) (d e : ℝ) (hd : d ≤ σ)
    (hd2 : 2 * d ≤ degL W v) (he : ee W.G (nbL W v) ≤ e)
    (hx : degH W v ≤ (o.ph : ℝ) / 1000000 * (degL W v - 2 * d))
    (hsl : 0 ≤ ((I.e0 : ℝ) / 1000000 / 2 - FVal) * degL W v + (d * (degL W v - d) - e))
    (hsv : o.sv.ev u w / 1000000000000000000000000000000 ≤
      (degH W v + (o.ph : ℝ) / 1000000 * degL W v) ^ 2 / 4 -
        (o.ph : ℝ) / 1000000 * degH W v * (degL W v - d) - ((o.ph : ℝ) / 1000000) ^ 2 * e) :
    Bd W v u w o := by
  have h1 := h.gap o hm hg
  have hf : (0 : ℝ) ≤ (o.ph : ℝ) / 1000000 := div_nonneg (by exact_mod_cast h0) (by norm_num)
  have a := h.I.e0
  simp only [IC.cell, val_real] at a
  have a2 := mul_le_mul_of_nonneg_right (by linarith :
    (I.e0 : ℝ) / 1000000 / 2 - FVal ≤ eps W / 2 - FVal) h.Bpos.le
  have := highT_un W h.hF h.eps_gt v h.hi d e _ hf (fun a ha => hd.trans (hσ.miss a ha)) hd2 he
    h.Bpos hm hx (by linarith) (by linarith)
  unfold Bd
  linarith

theorem VF.opt (h : VF W I S v u w) (o : Opt) (hs : (S.comp I o).side = true)
    (h0 : 0 ≤ (S.comp I o).ph) (hcs : ∀ c ∈ (S.comp I o).cs, 0 ≤ c.ev u w)
    (hm : degH W v + ((S.comp I o).ph : ℝ) / 1000000 * degL W v ≤ 1 / 2)
    (hg : 0 < (S.gapZ I (S.comp I o)).ev u w) : Bd W v u w (S.comp I o) := by
  obtain ⟨σ, hσ⟩ := exists_inner_cov W v
  have hB := h.Bpos
  have hls := h.tau_l hσ
  cases o with
  | base ph =>
    have hh := h.gap _ hm hg
    have e : (S.comp I (.base ph)).sv.ev u w = 0 := by
      change (⟨0, 0, 0, 0, 0, 0⟩ : Z2).ev u w = 0
      unfold Z2.ev; simp
    unfold Bd
    rw [e, zero_div, add_zero] at hh
    rw [e, zero_div, sub_zero]
    have hf : (0 : ℝ) ≤ ((S.comp I (.base ph)).ph : ℝ) / 1000000 :=
      div_nonneg (by exact_mod_cast h0) (by norm_num)
    set f := ((S.comp I (.base ph)).ph : ℝ) / 1000000
    have hx0 : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
    have hdeg := degH_add_degL W v
    have hv := h.hi
    have hf1 : f ≤ 1 := by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.mp hc) hB
      linarith
    rcases hm.eq_or_lt with q | q
    · obtain ⟨r, r0, r1, r2⟩ := exists_gap_radius (eps W) h.eps_gt
      exact highT_le W v r f h.hF (by linarith) r0 r1 r2 hf hf1 (by rw [q]; exact r1.le) hm
    · refine highT_le W v _ f h.hF (by linarith) ?_ q (by linarith) hf hf1 le_rfl hm
      have h1 : 0 ≤ degH W v + f * degL W v := add_nonneg hx0 (mul_nonneg hf hB.le)
      rcases h1.eq_or_lt with q0 | q0
      · rw [← q0] at hh
        have := h.eps_gt
        have := (Scaled.F_pos : 0 < FVal)
        linarith
      · exact q0
  | one ph eb =>
    simp only [SP.comp, List.mem_singleton, forall_eq] at hcs
    refine h.of_pp _ _ rfl h0 hm hg hcs hσ ?_
    have hE := h.eL eb
    rw [Z2.sub_ev, Z2.up_ev, Z2.up_ev, h.lm]
    have := trunc_le (B := degL W v) hls
    linarith
  | pp ph eb j dl =>
    have hcs' := hcs
    simp only [SP.comp, List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, Z2.sub_ev] at hcs'
    refine h.of_pp _ _ rfl h0 hm hg hcs'.1 hσ (h.pieces_ok eb hs hσ _ fun r hr => ?_)
    linarith [hcs'.2 r hr]
  | un ph eb =>
    have hcs' := hcs
    simp only [SP.comp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Z2.sub_ev, Z2.add_ev, Z2.up_ev, Z1.smul_ev, h.xL, h.BL, h.lL, h.lm, h.deB] at hcs'
    obtain ⟨c1, c2, c3⟩ := hcs'
    push_cast at c1 c2 c3
    have hE := h.eL eb
    refine h.of_un _ h0 hm hg hσ _ ((S.eL I eb).ev u w / 1000000000000000000) hls (by linarith) hE
      ?_ (by linarith) (le_of_eq ?_)
    · change _ ≤ (ph : ℝ) / 1000000 * _
      linarith
    · change (S.unS ph _ _).ev u w / _ = _
      rw [h.unS]
      have e : (⟨500000 - S.s, 0, 0⟩ : Z1).ev u w / 1000000 = 1 / 2 - (S.s : ℝ) / 1000000 := by
        unfold Z1.ev; push_cast; ring
      rw [e, h.B]
      change _ = (_ + (ph : ℝ) / 1000000 * _) ^ 2 / 4 - (ph : ℝ) / 1000000 * _ * _ -
        ((ph : ℝ) / 1000000) ^ 2 * _
      ring
  | uq ph eb s2 j dl =>
    have hs2 : (0 : ℝ) ≤ (s2 : ℝ) / 1000000 :=
      div_nonneg (by exact_mod_cast of_decide_eq_true hs) (by norm_num)
    have hcs' := hcs
    simp only [SP.comp, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Z2.sub_ev, Z2.add_ev, Z2.up_ev, Z1.smul_ev, Z1.addc_ev, h.xL, h.BL, h.dd, h.deB,
      h.unS] at hcs'
    obtain ⟨c1, c2, c3, c4, d1, d2, d3⟩ := hcs'
    set sv : ℝ := (S.comp I (.uq ph eb s2 j dl)).sv.ev u w with hsv
    have hE := h.eL eb
    set E := (S.eL I eb).ev u w / 1000000000000000000 with hEd
    have e1 : (⟨500000 - S.s, 0, 0⟩ : Z1).ev u w / 1000000 = 1 / 2 - (S.s : ℝ) / 1000000 := by
      unfold Z1.ev; push_cast; ring
    have e2 : (⟨s2 * 500000000000, 0, 0⟩ : Z1).ev u w / 1000000000000000000 =
        (s2 : ℝ) / 1000000 / 2 := by
      unfold Z1.ev; push_cast; ring
    rw [e1, h.lL] at d1
    rw [e2] at d3
    push_cast at c1 c2 c3 c4 d1 d2 d3
    set t := (s2 : ℝ) / 1000000 with ht
    have es : (s2 : ℝ) = 1000000 * t := by rw [ht]; ring
    rw [es] at c1 c2 c4 d2 d3
    set f := (ph : ℝ) / 1000000 with hf
    have ef : (ph : ℝ) = 1000000 * f := by rw [hf]; ring
    rw [ef] at c1
    have hf0 : 0 ≤ f := div_nonneg (by exact_mod_cast h0) (by norm_num)
    change degH W v + f * degL W v ≤ 1 / 2 at hm
    have eE : (S.eL I eb).ev u w = 1000000000000000000 * E := by rw [hEd]; ring
    rw [eE] at c3
    have hx0 : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
    rcases le_total t σ with q | q
    · refine h.of_un _ h0 hm hg hσ t E q (by linarith) hE ?_ (by linarith) ?_
      · change _ ≤ f * _; linarith
      · change sv / _ ≤ (_ + f * _) ^ 2 / 4 - f * _ * _ - f ^ 2 * _
        change 0 ≤ _ - sv at d2
        linarith
    · refine h.of_un _ h0 hm hg hσ σ (σ / 2) le_rfl (by linarith) hσ.half ?_ ?_ ?_
      · change _ ≤ f * _
        have := mul_le_mul_of_nonneg_left (by linarith : degL W v - 2 * t ≤ degL W v - 2 * σ) hf0
        linarith
      · -- concave in `σ` on `[0, t]`
        have hd0 : 0 ≤ ((I.e0 : ℝ) / 1000000 / 2 - FVal) * degL W v := by
          have a := h.g.e
          simp only [IC.cell, val_real] at a
          exact mul_nonneg (by linarith) hB.le
        have := conc (α := 1) (β := degL W v - 1 / 2)
          (γ := ((I.e0 : ℝ) / 1000000 / 2 - FVal) * degL W v) (q := 0) zero_le_one hσ.nn q
          (by linarith) (by linarith)
        linarith
      · change sv / _ ≤ (_ + f * _) ^ 2 / 4 - f * _ * _ - f ^ 2 * _
        change 0 ≤ _ - sv at d1 d3
        -- affine in `σ` on `[s - n, t]`
        have := conc (α := 0) (β := f * degH W v - f ^ 2 / 2)
          (γ := (degH W v + f * degL W v) ^ 2 / 4 - f * degH W v * degL W v)
          (q := sv / 1000000000000000000000000000000) le_rfl hls q
          (by have hBB := h.B; rw [hBB] at d1 ⊢; linarith) (by linarith)
        linarith

end DHK4.Shoulder
