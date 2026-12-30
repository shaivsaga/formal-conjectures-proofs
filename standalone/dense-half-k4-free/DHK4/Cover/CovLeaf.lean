module

public import DHK4.Cover.CovCell
public import DHK4.Cover.SumTest
public import DHK4.Cover.PriceTest
public import DHK4.Cover.HalfAvgUniform
public import DHK4.Cover.Edge
public import DHK4.Cover.Walk
public import DHK4.Cover.Rounded
public import DHK4.Shoulder.SignPoint

/-! # Soundness of the scalar leaves -/

@[expose] public section

namespace DHK4.Cover.Cov
open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts DHK4.Shoulder
open scoped BigOperators

variable {k : ℕ} {W : WeightedK4Free k} {c : Cell}

theorem lt_real {a b : ℚ} (h : a < b) : (a : ℝ) < b := Rat.cast_lt.mpr h
theorem le_real {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ b := Rat.cast_le.mpr h

/-- The bounds of a cell in the form used by the merged statements. -/
noncomputable def bd (c : Cell) (j s : ℝ) : Bounds where
  l := c.l
  h1 := c.h
  e := c.e
  E := c.E
  g0 := c.g
  G_lo := (c.Glo : ℚ)
  G_hi := (c.Ghi : ℚ)
  W_hi := c.W
  w_lo := (c.wlo : ℚ)
  U := (c.U : ℚ)
  u_lo := (c.ulo : ℚ)
  D_hi := (c.D : ℚ)
  j0 := j
  X := 1 - c.l - j
  s := s

theorem inB (I : In W c) (M : Num W c) {j s : ℝ} (hj : ∀ v, ¬ W.deg v < 1 / 2 → j ≤ tVal W - degH W v)
    (hs : TauGe W (aVal W + s)) : InBounds W (bd c j s) :=
  { h_lo := I.l, h_hi := I.h, h_half := M.half, h_lt_one := M.one, e_lo := I.e, e_hi := I.E, G_lo := M.Glo
    G_hi := M.Ghi, W_hi := I.Wt, w_lo := M.wlo, u_hi := M.U, u_lo := M.ulo, D_hi := M.D, tx_lo := hj
    x_hi := fun v hv => by
      have := hj v hv
      unfold tVal at this
      change _ ≤ 1 - (c.l : ℝ) - j
      linarith [I.l]
    tau_lo := hs }

theorem lam_half (I : In W c) (M : Num W c) : 1 / 2 < W.lam := lt_of_lt_of_le M.half I.l
theorem lam_one (I : In W c) (M : Num W c) : W.lam < 1 := lt_of_le_of_lt I.h M.one
theorem Glo_nn (M : Num W c) : (0 : ℝ) ≤ (c.Glo : ℚ) := by
  unfold Cell.Glo; rw [Rat.cast_max]; exact M.g0.trans (le_max_left _ _)

theorem j_sound (hF : W.FailsStrict (cExt : ℝ)) (I : In W c) (M : Num W c) {j : J} (h : j.ok c = true) :
    ∀ v, ¬ W.deg v < 1 / 2 → ((j.val : ℚ) : ℝ) ≤ tVal W - degH W v := by
  have hr := root_degree W c.e c.h (c.Glo : ℚ) hF (lam_half I M) I.h M.one M.e2 I.e (Glo_nn M) M.Glo
  have hF0 : 0 < FVal := Scaled.F_pos
  cases j with
  | a j =>
    simp only [J.ok, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h1 : (0 : ℝ) < j := by exact_mod_cast h1
    have h2 := le_real h2
    have h3 := lt_real h3
    push_cast [FQ_cast] at h2 h3
    obtain ⟨b, hb, h4, h5⟩ := hr.1
    intro v hv
    refine le_trans ?_ (h5 v hv)
    change (j : ℝ) ≤ _
    set d := (c.e : ℝ) / 2 + FVal / 4
    by_contra hcon
    push Not at hcon
    have h6 : d < j * b := (div_lt_iff₀ hb).mp hcon
    have h7 : 0 < b - d / j := by rw [sub_pos, div_lt_iff₀ h1]; linarith
    have h8 : (j : ℝ) ≤ d / j := by rw [le_div_iff₀ h1]; linarith
    have h9 : 0 < 1 - (j : ℝ) / b := by rw [sub_pos, div_lt_one hb]; linarith
    have h10 : b + d / b - (j + d / j) = (b - d / j) * (1 - j / b) := by field_simp; ring
    linarith [mul_pos h7 h9]
  | b j =>
    simp only [J.ok, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h1 : (0 : ℝ) < j := by exact_mod_cast h1
    have h2 := le_real h2
    have h3 := lt_real h3
    push_cast at h2 h3
    exact hr.2 j h1 h2 (by linarith [M.U])

/-- The clipped integral of the high misses, when the heavy part is at least `b`. -/
theorem clip_sum (I : In W c) (M : Num W c) {κ b : ℝ} (hκ : 0 < κ) (hb : b ≤ bHeavy W) :
    (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v * min 1 (missM W v / κ) else 0)
      ≤ (((c.D : ℚ) : ℝ) - b) / κ + b * min (3 / (c.l : ℝ)) (1 / κ) := by
  have hl := lam_half I M
  have hl0 : (0 : ℝ) < c.l := by linarith [M.half]
  set q := min (3 / (c.l : ℝ)) (1 / κ) with hq
  have hqκ : q ≤ 1 / κ := min_le_right _ _
  have h1 : (∑ v : Fin k, if ¬ (W.deg v < 1 / 2) then W.w v * min 1 (missM W v / κ) else 0)
      ≤ 1 / κ * DVal W + (q - 1 / κ) * bHeavy W := by
    rw [← high_miss_mass_eq_DVal]
    unfold bHeavy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hm := DHK4.Profile.missM_nn W v
    have hw := W.w_nonneg v
    by_cases hv : W.deg v < 1 / 2
    · simp only [hv, not_true_eq_false, ite_false, false_and, mul_zero, add_zero, le_refl]
    · by_cases hh : W.lam / 3 ≤ missM W v
      · simp only [hv, hh, not_false_eq_true, ite_true, and_self]
        have h2 : min 1 (missM W v / κ) ≤ missM W v * q := by
          rw [hq, mul_min_of_nonneg _ _ hm]
          refine min_le_min ?_ (le_of_eq (by ring))
          have h3 : 1 / (missM W v) ≤ 3 / (c.l : ℝ) := by
            have hm0 : 0 < missM W v := by linarith
            rw [div_le_div_iff₀ hm0 hl0]; linarith [I.l]
          have hm0 : 0 < missM W v := by linarith
          have := mul_le_mul_of_nonneg_left h3 hm
          rwa [mul_one_div_cancel hm0.ne'] at this
        have := mul_le_mul_of_nonneg_left h2 hw
        linarith
      · simp only [hv, hh, not_false_eq_true, ite_true, and_false, ite_false, mul_zero, add_zero]
        have := mul_le_mul_of_nonneg_left (min_le_right 1 (missM W v / κ)) hw
        refine this.trans (le_of_eq (by ring))
  have h4 := mul_le_mul_of_nonneg_left M.D (by positivity : 0 ≤ 1 / κ)
  have h5 := mul_nonneg (sub_nonneg.mpr hqκ) (sub_nonneg.mpr hb)
  have e : (((c.D : ℚ) : ℝ) - b) / κ = 1 / κ * ((c.D : ℚ) : ℝ) - 1 / κ * b := by ring
  rw [e]; linarith

theorem triv_tau (I : In W c) : TauGe W (aVal W + (1 / 2 - (c.h : ℝ))) := by
  intro S _
  have : 0 ≤ coverWeight W S := Finset.sum_nonneg fun v _ => W.w_nonneg v
  unfold aVal; linarith [I.h]

theorem triv_j (W : WeightedK4Free k) : ∀ v, ¬ W.deg v < 1 / 2 → (0 : ℝ) ≤ tVal W - degH W v :=
  fun v _ => by linarith [degH_le_t W v]

theorem bHeavy_nn (W : WeightedK4Free k) : 0 ≤ bHeavy W := by
  unfold bHeavy
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact mul_nonneg (W.w_nonneg v) (DHK4.Profile.missM_nn W v)
  · exact le_rfl

theorem round_sound (hF : W.FailsStrict (cExt : ℝ)) (I : In W c) (M : Num W c) {κ b : ℚ}
    (h : roundT c κ b = true) (hτ : TauGe W (κ : ℝ)) (hb : (b : ℝ) ≤ bHeavy W) : False := by
  simp only [roundT, decide_eq_true_eq] at h
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := h
  have hs := clip_sum I M (κ := (κ : ℝ)) (by exact_mod_cast h1) hb
  have eB : (((c.D : ℚ) : ℝ) - b) / κ + b * min (3 / (c.l : ℝ)) (1 / κ)
      = (((c.D - b) / κ + b * min (3 / c.l) (1 / κ) : ℚ) : ℝ) := by push_cast; ring
  rw [eB] at hs
  generalize ((c.D - b) / κ + b * min (3 / c.l) (1 / κ) : ℚ) = B at *
  refine rounded_refutes W (bd c 0 (1 / 2 - (c.h : ℝ))) (κ : ℝ) (B : ℝ) hF (inB I M (triv_j W) (triv_tau I))
    (by exact_mod_cast h1) hτ (lt_real h3) hs ?_ ?_ ?_ ?_
  · have := le_real h4; push_cast at this; exact this
  · have := lt_real h5; push_cast at this; exact this
  · have := lt_real h6; push_cast at this; exact this
  · rintro x (rfl | rfl)
    · have := lt_real h7; push_cast at this; exact this
    · have := lt_real h8; push_cast at this; exact this

theorem walk_sound (hF : W.FailsStrict (cExt : ℝ)) (I : In W c) (M : Num W c) {j κ b : ℚ}
    (hj : ∀ v, ¬ W.deg v < 1 / 2 → (j : ℝ) ≤ tVal W - degH W v) (h : walkT c j κ b = true)
    (hc : ∃ S, IsLowCover W S ∧ coverWeight W S ≤ (κ : ℝ)) (hb : bHeavy W ≤ (b : ℝ)) : False := by
  simp only [walkT, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have g1 := lt_real h1; have g2 := lt_real h2; have g3 := le_real h3; have g4 := lt_real h4
  have g5 := le_real h5; have g6 := le_real h6; have g7 := le_real h7; have g8 := lt_real h8
  have g9 := lt_real h9; have g10 := lt_real h10; have g11 := lt_real h11; have g12 := le_real h12
  push_cast [FQ_cast] at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  refine walk_refutes W (bd c j (1 / 2 - (c.h : ℝ))) (κ : ℝ) (b : ℝ) hF (inB I M hj (triv_tau I))
    g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 (fun hL => ?_) ?_ hc hb
  · have hL' : c.l - κ < 1 / 2 := by
      have : ((c.l - κ : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := by push_cast; exact hL
      exact_mod_cast this
    obtain ⟨a1, a2⟩ := h13 hL'
    have a1 := le_real a1; have a2 := lt_real a2
    push_cast [FQ_cast] at a1 a2
    exact ⟨a1, a2⟩
  · rcases h14 with h14 | h14
    · have := lt_real h14
      push_cast [FQ_cast] at this
      simp only [FVal] at this
      refine lt_of_le_of_lt (sub_le_self _ (Real.sqrt_nonneg _)) ?_
      dsimp only [bd]
      linarith
    · have := lt_real h14
      push_cast [FQ_cast] at this
      have h15 := Real.lt_sqrt_of_sq_lt this
      simp only [FVal] at h15
      rw [sub_lt_iff_lt_add]
      dsimp only [bd]
      linarith

theorem bHeavy_le (W : WeightedK4Free k) : bHeavy W ≤ DVal W := by
  rw [← high_miss_mass_eq_DVal]
  unfold bHeavy
  refine Finset.sum_le_sum fun v _ => ?_
  have := mul_nonneg (W.w_nonneg v) (DHK4.Profile.missM_nn W v)
  by_cases h1 : W.deg v < 1 / 2
  · rw [ite_eq_right (fun h => h.1 h1), ite_eq_right (not_not_intro h1)]
  · rw [ite_eq_left (show ¬ W.deg v < 1 / 2 from h1)]
    split_ifs
    · exact le_rfl
    · exact this

theorem f_sound (hF : W.FailsStrict (cExt : ℝ)) (I : In W c) (M : Num W c) {f : F0} {s : ℚ}
    (h : f.ok c s = true) : TauGe W (aVal W + (s : ℝ)) := by
  have hl := lam_half I M
  have ha : 0 < aVal W := sub_pos.mpr hl
  have hC : 0 < CVal W := lt_of_lt_of_le M.cm0 M.cm
  obtain ⟨t1, t2, t3, t4⟩ := tau_floor W hF hl hC
  obtain ⟨hu, hd, -, -⟩ := coord W hl
  have ha0 : (c.l : ℝ) - 1 / 2 ≤ aVal W := by unfold aVal; linarith [I.l]
  have ha1 : aVal W ≤ (c.h : ℝ) - 1 / 2 := by unfold aVal; linarith [I.h]
  have mono : ∀ {x y : ℝ}, x ≤ y → TauGe W y → TauGe W x := fun hxy hy S hS => hxy.trans (hy S hS)
  cases f with
  | triv =>
    simp only [F0.ok, decide_eq_true_eq] at h
    have h := le_real h
    push_cast at h
    intro S _
    have : 0 ≤ coverWeight W S := Finset.sum_nonneg fun v _ => W.w_nonneg v
    linarith
  | q =>
    simp only [F0.ok, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1 : (0 : ℝ) < s := by exact_mod_cast h1
      have h2 := le_real h2
      push_cast at h2
      have hQ : 0 < QCoord W ∨ QCoord W ≤ 0 := lt_or_ge 0 _
      have hv0 : (0 : ℝ) ≤ c.v := (mul_nonneg h1.le M.W0).trans h2
      have hz := z_nonneg W hF hl
      have hW : 0 < WCoord W := by
        have : 0 < 4 * W.lam * CVal W := by positivity
        linarith [I.v]
      have h3 : (s : ℝ) * WCoord W ≤ QCoord W :=
        (mul_le_mul_of_nonneg_left I.Wt h1.le).trans (h2.trans I.v)
      have hQ : 0 < QCoord W := lt_of_lt_of_le (mul_pos h1 hW) h3
      exact mono (by linarith [(le_div_iff₀ hW).mpr h3]) (t1 hQ)
    · have h1 : (s : ℝ) ≤ 0 := by exact_mod_cast h1
      have h2 := le_real h2
      push_cast at h2
      rcases lt_or_ge 0 (QCoord W) with hQ | hQ
      · have hz := z_nonneg W hF hl
        have hW : 0 < WCoord W := by
          have : 0 < 4 * W.lam * CVal W := by positivity
          linarith
        exact mono (by linarith [div_nonneg hQ.le hW.le]) (t1 hQ)
      · have h3 : (s : ℝ) * (2 * CVal W) ≤ QCoord W := by
          have := mul_le_mul_of_nonpos_left M.cm h1
          linarith [I.v]
        exact mono (by linarith [(le_div_iff₀ (by linarith : 0 < 2 * CVal W)).mpr h3]) (t2 hQ)
  | u =>
    simp only [F0.ok, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have h1 := le_real h1
    have h2 := le_real h2
    push_cast at h1 h2
    refine mono ?_ t3
    have h3 := lin_min (z := 2 * ((c.w' : ℚ) : ℝ) - 1) ha0 ha1
    have h4 := le_min (by linarith : (s : ℝ) - 2 * c.v ≤ ((c.l : ℝ) - 1 / 2) * (2 * ((c.w' : ℚ) : ℝ) - 1))
      (by linarith : (s : ℝ) - 2 * c.v ≤ ((c.h : ℝ) - 1 / 2) * (2 * ((c.w' : ℚ) : ℝ) - 1))
    have h5 := mul_le_mul_of_nonneg_left M.w' ha.le
    linarith [I.v]
  | d =>
    simp only [F0.ok, decide_eq_true_eq] at h
    have h := le_real h
    push_cast at h
    refine mono ?_ t4
    have h1 : (W.uMass - DVal W) / aVal W = W.lam - WCoord W - CVal W / aVal W := by
      rw [hu, hd]; field_simp; ring
    have h2 : CVal W / aVal W ≤ ((c.cp : ℚ) : ℝ) / ((c.l : ℝ) - 1 / 2) :=
      div_le_div₀ (hC.le.trans M.cp) M.cp (by linarith [M.half]) ha0
    have h3 : W.lam = aVal W + 1 / 2 := by unfold aVal; ring
    rw [h1]
    linarith [I.Wt]
  | w j κ =>
    simp only [F0.ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj, hw⟩, h⟩ := h
    have h := le_real h
    push_cast at h
    refine mono (y := (κ : ℝ)) (by linarith) fun S hS => ?_
    by_contra hn
    exact walk_sound hF I M (j_sound hF I M hj) hw ⟨S, hS, (not_le.mp hn).le⟩ ((bHeavy_le W).trans M.D)

theorem low_sound (hF : W.FailsStrict (cExt : ℝ)) (I : In W c) (M : Num W c) {r : ℚ} (h : lowT c r = true) :
    ∀ u v, W.G.Adj u v → W.deg u < 1 / 2 → W.deg v < 1 / 2 → (r : ℝ) ≤ missDelta W u + missDelta W v := by
  simp only [lowT, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have g1 := lt_real h1; have g2 := lt_real h2; have g3 := lt_real h3; have g4 := lt_real h4
  push_cast at g1 g2 g3 g4
  refine low_edge_delta W (bd c 0 (1 / 2 - (c.h : ℝ))) r hF (inB I M (triv_j W) (triv_tau I)) g1 g2 g3 g4 ?_
  intro y hy0 hy1
  change y ≤ (c.h : ℝ) - 1 / 2 + r at hy1
  change y / 2 - (1 - ((c.U : ℚ) : ℝ) / (c.l : ℝ) ^ 2) * y ^ 2 < (cExt : ℝ)
  have hρ : 0 < 1 - ((c.U : ℚ) : ℝ) / (c.l : ℝ) ^ 2 := by linarith
  rcases h5 with h5 | ⟨h5, h6⟩
  · have g5 := lt_real h5
    push_cast at g5
    set ρ := 1 - ((c.U : ℚ) : ℝ) / (c.l : ℝ) ^ 2
    have := sq_nonneg (ρ * y - 1 / 4)
    have h7 : 0 < ρ * ((cExt : ℝ) - (y / 2 - ρ * y ^ 2)) := by linarith
    linarith [(mul_pos_iff_of_pos_left hρ).mp h7]
  · have g5 := le_real h5; have g6 := lt_real h6
    push_cast at g5 g6
    set ρ := 1 - ((c.U : ℚ) : ℝ) / (c.l : ℝ) ^ 2
    set Y := (c.h : ℝ) - 1 / 2 + r
    have h7 := mul_nonneg (sub_nonneg.mpr hy1) (by linarith [mul_nonneg hρ.le (sub_nonneg.mpr hy1)] :
      0 ≤ 1 / 2 - ρ * (Y + y))
    linarith

/-- The stability region used by the `core` leaf. -/
def RegionSpec (T : List Slab) : Prop :=
  ∀ s ∈ T, ∀ {k : ℕ} (W : WeightedK4Free k), (s.1 : ℝ) / 100000 ≤ W.lam → W.lam ≤ (s.2.1 : ℝ) / 100000 →
    DVal W ≤ (s.2.2.1 : ℝ) / 100000 → W.uMass ≤ (s.2.2.2 : ℝ) / 100000 → ¬ W.FailsStrict (cExt : ℝ)

theorem two_w (W : WeightedK4Free k) : 2 * W.wMass = ∑ v, hi W v * degH W v := by
  rw [← hi_edges]; unfold ee; simp only [hi_nb]; ring

theorem leaf_sound {T : List Slab} (hT : RegionSpec T) (hF : W.FailsStrict (cExt : ℝ)) (hc : c.ok = true)
    (I : In W c) {L : Leaf} (h : leafOK T c L = true) : False := by
  have M := num_of_in hF hc I
  have hl := lam_half I M
  have h1 := lam_one I M
  have ha : 0 < aVal W := sub_pos.mpr hl
  have ha0 : (c.l : ℝ) - 1 / 2 ≤ aVal W := by unfold aVal; linarith [I.l]
  have hcover : ∀ {κ : ℝ}, ¬ TauGe W κ → ∃ S, IsLowCover W S ∧ coverWeight W S ≤ κ := fun hn => by
    unfold TauGe at hn; push Not at hn
    obtain ⟨S, h1, h2⟩ := hn; exact ⟨S, h1, h2.le⟩
  cases L with
  | G =>
    simp only [leafOK, decide_eq_true_eq] at h
    linarith [lt_real h, M.Ghi, I.g]
  | z =>
    simp only [leafOK, decide_eq_true_eq] at h
    have h := lt_real h.1
    push_cast at h
    have := mul_le_mul I.l M.cm M.cm0.le (by linarith : 0 ≤ W.lam)
    linarith [z_nonneg W hF hl, I.Wt, I.v]
  | uneg =>
    simp only [leafOK, decide_eq_true_eq] at h
    have h := lt_real h; push_cast at h
    linarith [M.U, DHK4.Profile.uMass_nn W]
  | dneg =>
    simp only [leafOK, decide_eq_true_eq] at h
    have h := lt_real h; push_cast at h
    linarith [M.D, DHK4.Profile.DVal_nn W]
  | turan =>
    simp only [leafOK, decide_eq_true_eq] at h
    have h := lt_real h.1; push_cast at h
    have h2 := clique_bound W (hi_nn W)
    rw [hi_edges, hi_sum] at h2
    have h3 : tVal W ^ 2 ≤ (1 - (c.l : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by unfold tVal; linarith) (by unfold tVal; linarith [I.l]) 2
    linarith [M.wlo]
  | excess =>
    simp only [leafOK, decide_eq_true_eq] at h
    have h := lt_real h; push_cast at h
    linarith [DHK4.Profile.Z_le_half_p W, DHK4.Profile.p_le_t W, M.Glo, I.e, I.l]
  | cap =>
    simp only [leafOK, decide_eq_true_eq] at h
    obtain ⟨b, hb, h4, -⟩ := (root_degree W c.e c.h (c.Glo : ℚ) hF hl I.h M.one M.e2 I.e (Glo_nn M) M.Glo).1
    have hF0 : 0 < FVal := Scaled.F_pos
    have hd : 0 < (c.e : ℝ) / 2 + FVal / 4 := by linarith [M.e2]
    have h5 : 0 ≤ (1 : ℝ) / 2 - (c.Glo : ℚ) / c.h := by linarith [div_pos hd hb]
    have h6 := lt_real (h (by
      have : ((0 : ℚ) : ℝ) ≤ ((1 / 2 - c.Glo / c.h : ℚ) : ℝ) := by push_cast; exact h5
      exact_mod_cast this))
    push_cast [FQ_cast] at h6
    set A := (1 : ℝ) / 2 - (c.Glo : ℚ) / c.h
    have h7 : ((c.e : ℝ) / 2 + FVal / 4) / b * b = (c.e : ℝ) / 2 + FVal / 4 := div_mul_cancel₀ _ hb.ne'
    have h8 := mul_le_mul_of_nonneg_right h4 hb.le
    linarith [sq_nonneg (A - 2 * b)]
  | xw j =>
    simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hj, h, -⟩ := h
    have hj := j_sound hF I M hj
    have h := lt_real h; push_cast at h
    have ht : tVal W ≤ 1 - (c.l : ℝ) := by unfold tVal; linarith [I.l]
    have ht0 : 0 < tVal W := by unfold tVal; linarith
    have h2 : 2 * W.wMass ≤ (1 - (c.l : ℝ) - (j.val : ℚ)) * tVal W := by
      rw [two_w, ← hi_sum W, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hv : W.deg v < 1 / 2
      · have : hi W v = 0 := by unfold hi; exact ite_eq_left hv
        simp [this]
      · have := mul_le_mul_of_nonneg_left (by linarith [hj v hv] :
          degH W v ≤ 1 - (c.l : ℝ) - (j.val : ℚ)) (hi_nn W v)
        linarith
    have hw0 : 0 ≤ W.wMass := by rw [← hi_edges]; exact ee_nonneg W.G (hi_nn W)
    have h3 : 0 ≤ 1 - (c.l : ℝ) - (j.val : ℚ) := by
      by_contra hn; push Not at hn
      linarith [mul_neg_of_neg_of_pos hn ht0]
    linarith [mul_le_mul_of_nonneg_left ht h3, M.wlo]
  | core s =>
    simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hs, a1, a2, a3, a4⟩ := h
    have a1 := le_real a1; have a2 := le_real a2; have a3 := le_real a3; have a4 := le_real a4
    push_cast at a1 a2 a3 a4
    exact hT s (List.contains_iff_mem.mp hs) W (a1.trans I.l) (I.h.trans a2) (M.D.trans a3) (M.U.trans a4) hF
  | sum j f s =>
    simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj, hf⟩, -, h2, h3⟩ := h
    have h2 := lt_real h2; have h3 := lt_real h3
    push_cast at h2 h3
    have h4 := sum_test W _ (inB I M (j_sound hF I M hj) (f_sound hF I M hf)) h2
    change ((c.l : ℝ) - 1 / 2 + s) * W.wMass ≤ (1 - (c.l : ℝ) - (j.val : ℚ)) * (c.D : ℚ) at h4
    linarith [mul_le_mul_of_nonneg_left M.wlo h2.le]
  | edge r =>
    simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hr, -, h2⟩ := h
    have h2 := lt_real h2; push_cast at h2
    have hr0 : (0 : ℝ) < r := by
      simp only [lowT, decide_eq_true_eq] at hr; exact_mod_cast hr.1
    have h3 := edge_test W r hl.le hr0 (low_sound hF I M hr)
    obtain ⟨hu, hd, -, -⟩ := coord W hl
    have h4 : 2 * W.uMass = DVal W - CVal W + QCoord W + aVal W * W.lam := by rw [hu, hd]; ring
    have h5 := mul_le_mul_of_nonneg_right h3 hr0.le
    have e1 : (aVal W * DVal W / r + DVal W) * r = aVal W * DVal W + DVal W * r := by field_simp
    rw [e1] at h5
    -- `r (a h - C + Q) ≤ (2a + r) D`
    have h6 : r * (aVal W * W.lam - CVal W + QCoord W) ≤ (2 * aVal W + r) * DVal W := by
      have : r * (2 * W.uMass) = r * (DVal W - CVal W + QCoord W + aVal W * W.lam) := by rw [h4]
      linarith
    have hG := GVal_nonneg W
    have hCQ : CVal W - QCoord W = GVal W := by unfold QCoord; ring
    obtain ⟨x, hx⟩ : ∃ x, x = W.lam - (c.l : ℝ) := ⟨_, rfl⟩
    have hx0 : 0 ≤ x := by linarith [I.l]
    have ea : aVal W = (c.l : ℝ) - 1 / 2 + x := by unfold aVal; rw [hx]; ring
    have el : W.lam = (c.l : ℝ) + x := by rw [hx]; ring
    set a0 := (c.l : ℝ) - 1 / 2 with ha0'
    have ha00 : 0 < a0 := by linarith [M.half]
    have hl0 : (0 : ℝ) < c.l := by linarith [M.half]
    have h7 : (2 * aVal W + r) * (r * ((c.l : ℝ) * a0 - CVal W + QCoord W))
        ≤ (2 * a0 + r) * (r * (aVal W * W.lam - CVal W + QCoord W)) := by
      have h8 : (2 * a0 + r) * (aVal W * W.lam - CVal W + QCoord W)
          - (2 * aVal W + r) * ((c.l : ℝ) * a0 - CVal W + QCoord W)
          = x * (2 * a0 ^ 2 + r * (c.l + a0) + 2 * a0 * x + r * x + 2 * GVal W) := by
        rw [← hCQ, ea, el]; ring
      have h9 : 0 ≤ x * (2 * a0 ^ 2 + r * (c.l + a0) + 2 * a0 * x + r * x + 2 * GVal W) := by positivity
      have := mul_nonneg hr0.le (h8 ▸ h9)
      linarith
    have h10 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 2 * a0 + r)
    have hp : 0 < 2 * aVal W + r := by linarith
    have h11 : r * ((c.l : ℝ) * a0 - CVal W + QCoord W) ≤ (2 * a0 + r) * DVal W := by
      refine le_of_mul_le_mul_left ?_ hp
      linarith
    have h12 := mul_le_mul_of_nonneg_left M.D (by positivity : 0 ≤ 2 * a0 + r)
    have h13 := mul_le_mul_of_nonneg_left (by linarith [M.cp, I.v] :
      (c.l : ℝ) * a0 - (c.cp : ℚ) + c.v ≤ (c.l : ℝ) * a0 - CVal W + QCoord W) hr0.le
    linarith
  | price f s r =>
    simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hr, hf⟩, -, h2, h3, h4, h5⟩ := h
    have h2 := lt_real h2; have h3 := lt_real h3; have h4 := le_real h4; have h5 := lt_real h5
    push_cast at h2 h3 h4 h5
    have hr0 : (0 : ℝ) < r := by
      simp only [lowT, decide_eq_true_eq] at hr; exact_mod_cast hr.1
    have hτ := f_sound hF I M hf
    have h6 := price_test W _ r s hF (inB I M (triv_j W) hτ) hr0 h2 hτ h3 h4 (low_sound hF I M hr)
    change (r : ℝ) / 2 * min 1 (((c.l : ℝ) - 1 / 2 + s) / ((c.l : ℝ) - 1 / 2)) ≤ _ at h6
    linarith [I.Wt]
  | round f s =>
    simp only [leafOK, Bool.and_eq_true] at h
    obtain ⟨⟨hf, -⟩, hr⟩ := h
    refine round_sound hF I M hr (fun S hS => le_trans ?_ (f_sound hF I M hf S hS))
      (by rw [Rat.cast_zero]; exact bHeavy_nn W)
    push_cast; linarith
  | clip j f s κ b =>
    simp only [leafOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hj, hf⟩, -⟩, hw⟩, hr1⟩, hr2⟩ := h
    by_cases hτ : TauGe W (κ : ℝ)
    · exact round_sound hF I M hr1 hτ (by rw [Rat.cast_zero]; exact bHeavy_nn W)
    · rcases le_total (bHeavy W) (b : ℝ) with hb | hb
      · exact walk_sound hF I M (j_sound hF I M hj) hw (hcover hτ) hb
      · refine round_sound hF I M hr2 (fun S hS => le_trans ?_ (f_sound hF I M hf S hS)) hb
        push_cast; linarith
  | walkround j κ =>
    simp only [leafOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hj, -⟩, hw⟩, hr⟩ := h
    by_cases hτ : TauGe W (κ : ℝ)
    · exact round_sound hF I M hr hτ (by rw [Rat.cast_zero]; exact bHeavy_nn W)
    · exact walk_sound hF I M (j_sound hF I M hj) hw (hcover hτ) ((bHeavy_le W).trans M.D)

end DHK4.Cover.Cov
