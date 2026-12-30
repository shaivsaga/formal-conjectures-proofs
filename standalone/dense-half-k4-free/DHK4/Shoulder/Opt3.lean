module

public import DHK4.Shoulder.Checker3
public import DHK4.Shoulder.Save3

/-! Every option of a version-3 sign leaf really bounds `highT`. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

theorem F_eq : FVal = 151 / 12996 := by norm_num [FVal, cExt]

theorem conc {α β γ q t0 t1 t : ℝ} (hα : 0 ≤ α) (h0 : t0 ≤ t) (h1 : t ≤ t1)
    (p0 : q ≤ γ + β * t0 - α * t0 ^ 2) (p1 : q ≤ γ + β * t1 - α * t1 ^ 2) :
    q ≤ γ + β * t - α * t ^ 2 := by
  rcases (h0.trans h1).eq_or_lt with h | h
  · have : t = t0 := le_antisymm (by rw [h]; exact h1) h0
    rw [this]; exact p0
  · have e : (t1 - t0) * (γ + β * t - α * t ^ 2) = (t1 - t) * (γ + β * t0 - α * t0 ^ 2) +
        (t - t0) * (γ + β * t1 - α * t1 ^ 2) + α * ((t - t0) * (t1 - t) * (t1 - t0)) := by ring
    have a := mul_le_mul_of_nonneg_left p0 (sub_nonneg.mpr h1)
    have b := mul_le_mul_of_nonneg_left p1 (sub_nonneg.mpr h0)
    have c := mul_nonneg hα (mul_nonneg (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))
      (sub_nonneg.mpr h.le))
    refine le_of_mul_le_mul_left ?_ (sub_pos.mpr h)
    rw [e]; linarith

/-- `t (B - t)` below the truncated inner cover number. -/
theorem trunc_le {B σ t : ℝ} (h : t ≤ σ) :
    t * (B - t) ≤ min σ (B / 2) * (B - min σ (B / 2)) := by
  rcases le_total σ (B / 2) with q | q
  · rw [min_eq_left q]
    have := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ B - σ - t)
    linarith
  · rw [min_eq_right q]
    linarith [sq_nonneg (B / 2 - t)]

theorem eeJ_le_u (v : Fin k) : ee W.G (nbL W v) ≤ W.uMass := by
  have h5 := ee_add W.G (nbL W v) (fun u => lo W u - nbL W v u)
  have e2 : (fun u => nbL W v u + (lo W u - nbL W v u)) = lo W := by funext u; ring
  have h0 : ∀ u, 0 ≤ lo W u - nbL W v u := fun u => sub_nonneg.mpr (nbL_le W v u)
  have h1 := ee_nonneg W.G h0
  have h2 : 0 ≤ ∑ u, nbL W v u * nb W.G (fun u => lo W u - nbL W v u) u :=
    Finset.sum_nonneg fun u _ => mul_nonneg (nbL_nn W v u) (nb_nonneg W.G h0 u)
  rw [e2, lo_edges] at h5
  linarith

/-- The data of one high vertex in the coordinates `(u, w)` of a sign leaf. -/
structure VF (I : IC) (S : SP) (v : Fin k) (u w : ℝ) : Prop where
  hF : W.FailsStrict (cExt : ℝ)
  g : Good I.cell
  I : InC W I.cell
  hi : ¬ W.deg v < 1 / 2
  hx : (S.X : ℝ) * u = 1000000 * degH W v
  hY : (S.Yb : ℝ) * w = 1000000 * (W.deg v - 1 / 2)
  tau : TauGe W (aVal W + (S.s : ℝ) / 1000000)
  r0 : ee W.G (nbL W v) ≤ (S.r0 : ℝ) / 1000000 * degL W v / 2

theorem val_real (n : ℤ) : ((val n : ℚ) : ℝ) = (n : ℝ) / 1000000 := by unfold val; push_cast; ring

section
variable {W} {I : IC} {S : SP} {v : Fin k} {u w : ℝ} (h : VF W I S v u w)
include h

omit h in
theorem VF.B' : degL W v = 1 / 2 - degH W v + (W.deg v - 1 / 2) := by
  linarith [degH_add_degL W v]

theorem VF.B : degL W v = 1 / 2 - degH W v + (W.deg v - 1 / 2) :=
  have _ := h; VF.B'

theorem VF.xL : S.xL.ev u w = 1000000 * degH W v := by
  unfold SP.xL Z1.ev; push_cast; linear_combination h.hx
theorem VF.BL : S.BL.ev u w = 1000000 * degL W v := by
  rw [h.B]; unfold SP.BL Z1.ev; push_cast; linear_combination h.hY - h.hx
theorem VF.nL : S.nL.ev u w = 1000000 * (degH W v - (W.deg v - 1 / 2)) := by
  unfold SP.nL Z1.ev; push_cast; linear_combination h.hx - h.hY
theorem VF.lL : S.lL.ev u w = 1000000 * ((S.s : ℝ) / 1000000 - degH W v + (W.deg v - 1 / 2)) := by
  unfold SP.lL Z1.ev; push_cast; linear_combination h.hY - h.hx
theorem VF.mL (ph : ℤ) : (S.mL ph).ev u w =
    1000000000000 * (degH W v + (ph : ℝ) / 1000000 * degL W v) := by
  rw [h.B]; unfold SP.mL Z1.ev; push_cast
  linear_combination (1000000 - (ph : ℝ)) * h.hx + (ph : ℝ) * h.hY
theorem VF.dd (d c : ℤ) : (S.dd d c).ev u w =
    1000000000000000000 * ((d : ℝ) / 1000000 * (degL W v - (c : ℝ) / 1000000)) := by
  unfold SP.dd; rw [Z1.smul_ev, Z1.addc_ev, h.BL]; push_cast; ring
theorem VF.lm : S.lm.ev u w = 1000000000000000000 *
    (((S.s : ℝ) / 1000000 - degH W v + (W.deg v - 1 / 2)) *
      (degL W v - ((S.s : ℝ) / 1000000 - degH W v + (W.deg v - 1 / 2)))) := by
  unfold SP.lm; rw [Z1.smul_ev, h.lL, h.B]; push_cast; ring

theorem VF.half : 1 / 2 < W.lam := lt_of_lt_of_le h.g.h h.I.h0
theorem VF.Bpos : 0 < degL W v := by
  have h1 := degH_le_t W v
  have h2 := degH_add_degL W v
  have h3 := h.half
  have h4 := h.hi
  unfold tVal at h1
  linarith
theorem VF.eps_gt : 2 * FVal < eps W := lt_of_lt_of_le h.g.e h.I.e0

theorem VF.u1 : W.uMass ≤ (SP.u1 I : ℝ) / 1000000000000 := by
  have hu := u_formula W h.half
  have a := h.I.w1; have b := h.I.h1; have c := h.I.e0; have d := h.I.G0
  simp only [IC.cell, val_real] at a b c d
  unfold SP.u1 aVal at *
  push_cast
  linarith

/-- The two admissible bounds for `e(J)`. -/
theorem VF.eL (eb : Bool) : ee W.G (nbL W v) ≤ (S.eL I eb).ev u w / 1000000000000000000 := by
  unfold SP.eL
  cases eb with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine (eeJ_le_u W v).trans (h.u1.trans (le_of_eq ?_))
    unfold Z1.ev; push_cast; ring
  | true =>
    simp only [ite_true]
    refine h.r0.trans (le_of_eq ?_)
    rw [Z1.smul_ev, h.BL]; push_cast; ring

/-- The gap form in real terms. -/
theorem VF.gap (o : SP.OD) (hm : degH W v + (o.ph : ℝ) / 1000000 * degL W v ≤ 1 / 2)
    (hg : 0 < (S.gapZ I o).ev u w) :
    0 < FVal * (degH W v + (o.ph : ℝ) / 1000000 * degL W v) ^ 2 -
      (eps W / 2 - FVal) * (1 - 2 * (degH W v + (o.ph : ℝ) / 1000000 * degL W v)) +
      o.sv.ev u w / 1000000000000000000000000000000 := by
  unfold SP.gapZ SP.mm at hg
  rw [Z2.sub_ev, Z2.add_ev, Z2.smul_ev, Z2.smul_ev, Z2.up_ev, Z1.smul_ev, Z1.addc_ev, Z1.smul_ev,
    Z2.mul_ev, h.mL] at hg
  have a := h.I.e1
  simp only [IC.cell, val_real] at a
  set m := degH W v + (o.ph : ℝ) / 1000000 * degL W v
  have h1 : (eps W / 2 - FVal) * (1 - 2 * m) ≤ ((I.e1 : ℝ) / 1000000 / 2 - FVal) * (1 - 2 * m) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [F_eq] at h1 ⊢
  push_cast at hg
  linarith

theorem VF.tau_l {σ : ℝ} (hσ : InnerCov W v σ) :
    (S.s : ℝ) / 1000000 - degH W v + (W.deg v - 1 / 2) ≤ σ := by
  have := hσ.tau _ h.tau
  rw [missM_eq] at this
  linarith

/-- What an option delivers. -/
def Bd (W : WeightedK4Free k) (v : Fin k) (u w : ℝ) (o : SP.OD) : Prop :=
  highT W v ≤ eps W / 2 - FVal * (1 - (degH W v + (o.ph : ℝ) / 1000000 * degL W v)) ^ 2 +
    (o.ph : ℝ) / 1000000 * GVal W - o.sv.ev u w / 1000000000000000000000000000000

theorem VF.of_pp (o : SP.OD) (q : Z2) (hsv : o.sv = q.smul (o.ph ^ 2)) (h0 : 0 ≤ o.ph)
    (hm : degH W v + (o.ph : ℝ) / 1000000 * degL W v ≤ 1 / 2)
    (hg : 0 < (S.gapZ I o).ev u w) (hq0 : 0 ≤ q.ev u w) {σ : ℝ} (hσ : InnerCov W v σ)
    (hq : q.ev u w / 1000000000000000000 ≤
      min σ (degL W v / 2) * (degL W v - min σ (degL W v / 2)) - ee W.G (nbL W v)) :
    Bd W v u w o := by
  have h1 := h.gap o hm hg
  have e : o.sv.ev u w / 1000000000000000000000000000000 =
      ((o.ph : ℝ) / 1000000) ^ 2 * (q.ev u w / 1000000000000000000) := by
    rw [hsv, Z2.smul_ev]; push_cast; ring
  have hf : (0 : ℝ) ≤ (o.ph : ℝ) / 1000000 := div_nonneg (by exact_mod_cast h0) (by norm_num)
  unfold Bd
  rw [e] at h1 ⊢
  exact highT_pp W h.hF h.eps_gt v h.hi hσ.miss _ _ hf h.Bpos hm
    (div_nonneg hq0 (by norm_num)) hq h1

/-- The saving read off the inner cover number, all regimes. -/
theorem VF.pieces_ok (eb : Bool) (hs : S.ppSide I = true) {σ : ℝ} (hσ : InnerCov W v σ) (q : ℝ)
    (hq : ∀ r ∈ S.pieces I eb, q ≤ r.ev u w) : q / 1000000000000000000 ≤
      min σ (degL W v / 2) * (degL W v - min σ (degL W v / 2)) - ee W.G (nbL W v) := by
  simp only [SP.ppSide, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨s0, s1⟩, k1⟩, k2⟩, k3⟩, k4⟩, w1⟩, wp⟩ := hs
  have s0' : (0 : ℝ) < S.s := by exact_mod_cast s0
  have s1' : (I.h1 : ℝ) - 500000 ≤ S.s1 := by exact_mod_cast s1
  have k1' : (0 : ℝ) ≤ S.k1 := by exact_mod_cast k1
  have k2' : (0 : ℝ) ≤ S.k2 := by exact_mod_cast k2
  have k3' : (S.k2 : ℝ) * S.s ≤ S.k1 * 1000000 := by exact_mod_cast k3
  have k4' := (Rat.cast_le (K := ℝ)).mpr k4
  have w1' := (Rat.cast_le (K := ℝ)).mpr w1
  have wp' := (Rat.cast_le (K := ℝ)).mpr wp
  push_cast [cQ_cast, val_real] at k4' w1' wp'
  have hl := h.half
  have he : 0 ≤ eps W := by
    linarith [h.eps_gt, (Scaled.F_pos : 0 < FVal)]
  have ha : 0 < aVal W := by unfold aVal; linarith
  have ha0 : ((I.h0 : ℝ) - 500000) / 1000000 ≤ aVal W := by
    have := h.I.h0; simp only [IC.cell, val_real] at this; unfold aVal; linarith
  have ha1 : aVal W ≤ ((I.h1 : ℝ) - 500000) / 1000000 := by
    have := h.I.h1; simp only [IC.cell, val_real] at this; unfold aVal; linarith
  have hu := h.u1
  have hJu := eeJ_le_u W v
  have hE := h.eL eb
  have hls := h.tau_l hσ
  have hMe := missM_eq W v
  -- the seven bounds in real terms
  simp only [SP.pieces, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Z2.add_ev, Z2.sub_ev, Z2.up_ev, Z2.smul_ev, Z2.mul_ev, Z1.smul_ev, Z1.addc_ev, h.nL, h.lm,
    h.dd] at hq
  obtain ⟨p0, p1, p2, p3, -, p5, p6⟩ := hq
  push_cast at p0 p1 p2 p3 p5 p6 hu
  set B := degL W v
  set n := degH W v - (W.deg v - 1 / 2) with hn
  set s : ℝ := (S.s : ℝ) / 1000000 with hsd
  set eJ := ee W.G (nbL W v)
  set U : ℝ := (SP.u1 I : ℝ) / 1000000000000 with hU
  have eU : (SP.u1 I : ℝ) = 1000000000000 * U := by rw [hU]; ring
  set a := aVal W
  set κ1 : ℝ := (S.k1 : ℝ) / 1000000 with hκ1
  set κ2 : ℝ := (S.k2 : ℝ) / 1000000 with hκ2
  have hκ1' : 0 ≤ κ1 := div_nonneg k1' (by norm_num)
  have hκ2' : 0 ≤ κ2 := div_nonneg k2' (by norm_num)
  set q' := q / 1000000000000000000 with hq'
  have eq' : q = 1000000000000000000 * q' := by rw [hq']; ring
  set t1 : ℝ := (S.s1 : ℝ) / 1000000 with ht1
  set ω : ℝ := (S.wp : ℝ) / 1000000 with hω
  have ewp : (S.wp : ℝ) = 1000000 * ω := by rw [hω]; ring
  have es1 : (S.s1 : ℝ) = 1000000 * t1 := by rw [ht1]; ring
  set b0 : ℝ := ((I.h0 : ℝ) - 500000) / 1000000 with hb0
  have eh0 : (I.h0 : ℝ) - 500000 = 1000000 * b0 := by rw [hb0]; ring
  rw [eh0] at p0 p1 p3
  rw [ewp] at p3 p5
  rw [es1] at p5
  rw [eq'] at p3 p5 p6
  have hat : a ≤ t1 := ha1.trans (div_le_div_of_nonneg_right s1' (by norm_num))
  have hln : s - degH W v + (W.deg v - 1 / 2) = s - n := by rw [hn]; ring
  rw [hln] at p0 hls
  have hWω : WCoord W ≤ ω := by
    refine le_trans ?_ wp'
    have b := h.I.w1
    simp only [IC.cell, val_real] at b wp' w1'
    unfold WCoord
    have : ((cExt : ℝ) - (I.w1 : ℝ) / 1000000) / ((I.h1 : ℝ) / 1000000 - 1 / 2) ≤
        ((cExt : ℝ) - W.wMass) / aVal W :=
      div_le_div₀ (by linarith) (by linarith) ha (by linarith)
    have e : (W.wMass - (cExt : ℝ)) / aVal W = -(((cExt : ℝ) - W.wMass) / aVal W) := by ring
    simp only [IC.cell, val_real]
    linarith
  rcases le_total t1 σ with c1 | c1
  · have := trunc_le (B := B) c1
    linarith
  rcases le_total a σ with c2 | c2
  · have h1 := hσ.hiC h.hF hl he c2
    have h2 := mul_le_mul_of_nonneg_left hWω hσ.nn
    have h3 := conc (α := 1) (β := B - ω) (γ := 0) (q := q') zero_le_one (ha0.trans c2) c1
      (by linarith) (by linarith)
    have := trunc_le (B := B) (le_refl σ)
    linarith
  · have hz : 0 < missM W v - a + σ := by
      rw [hMe]
      have : 0 < s := div_pos s0' (by norm_num)
      linarith
    have h1 := hσ.loC h.hF hl he c2 hz
    have hM0 : 0 ≤ missM W v := by unfold missM; linarith [degL_le_lam W v]
    have hQ : (cExt : ℝ) - (I.e1 : ℝ) / 1000000 / 2 - (I.G1 : ℝ) / 1000000 ≤ QCoord W := by
      have b := h.I.e1; have c := h.I.G1
      simp only [IC.cell, val_real] at b c
      unfold QCoord CVal; linarith
    set z := missM W v - a + σ
    set M := missM W v
    -- tangent bound for the outer cover
    have hkey : M * (κ1 - κ2 * z) ≤ W.uMass - eJ := by
      rcases hκ2'.eq_or_lt with q0 | q0
      · have : κ1 = 0 := by
          have : κ1 ^ 2 ≤ 0 := by
            have := k4'
            rw [← q0] at this
            simpa using this
          exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
        rw [this, ← q0]; linarith
      · have h2 : 4 * κ2 * (z * (κ1 - κ2 * z)) ≤ 4 * κ2 * QCoord W := by
          have h3 : 4 * κ2 * ((cExt : ℝ) - (I.e1 : ℝ) / 1000000 / 2 - (I.G1 : ℝ) / 1000000) ≤
            4 * κ2 * QCoord W := mul_le_mul_of_nonneg_left hQ (by linarith)
          have h4 : κ1 ^ 2 ≤ 4 * κ2 *
            ((cExt : ℝ) - (I.e1 : ℝ) / 1000000 / 2 - (I.G1 : ℝ) / 1000000) := by
            have := k4'
            simp only [IC.cell, val_real] at this
            exact this
          linarith [sq_nonneg (2 * κ2 * z - κ1)]
        have h5 := le_of_mul_le_mul_left h2 (by linarith)
        have h6 := mul_le_mul_of_nonneg_right h5 hM0
        have h7 : z * (M * (κ1 - κ2 * z)) ≤ z * (W.uMass - eJ) := by linarith
        exact le_of_mul_le_mul_left h7 hz
    have hks : 0 ≤ κ1 - κ2 * s := by
      rw [hκ1, hκ2, hsd]
      have : 0 ≤ ((S.k1 : ℝ) * 1000000 - S.k2 * S.s) / 1000000000000 :=
        div_nonneg (by linarith) (by norm_num)
      linarith
    have hMn : M = a + n := by rw [hn]; exact hMe
    -- concave in the inner cover number, with ends `s - n` and `a`
    have e0 : q' ≤ (s - n) * (B - (s - n)) - U + M * (κ1 - κ2 * s) := by
      have := mul_le_mul_of_nonneg_right (by linarith :
        b0 + n ≤ M) hks
      rw [eU, eq'] at p0
      have e : ((S.k1 : ℝ) * 1000000 - S.k2 * S.s) = 1000000000000 * (κ1 - κ2 * s) := by
        rw [hκ1, hκ2, hsd]; ring
      rw [e] at p0
      linarith
    have e1 : q' ≤ (-U + κ1 * n - κ2 * n ^ 2) + (B + κ1 - 2 * κ2 * n) * a - (1 + κ2) * a ^ 2 := by
      have ek1 : (S.k1 : ℝ) = 1000000 * κ1 := by rw [hκ1]; ring
      have ek2 : (S.k2 : ℝ) = 1000000 * κ2 := by rw [hκ2]; ring
      rw [eU, eq', ek1, ek2] at p1 p2
      exact conc (by linarith) ha0 ha1 (by linarith) (by linarith)
    have e2 := conc (α := 1) (β := B - M * κ2) (γ := -U + M * (κ1 - κ2 * n)) (q := q') (t := σ)
      (t0 := s - n) (t1 := a) zero_le_one hls c2 (by linarith) (by rw [hMn]; linarith)
    have hzn : z = n + σ := by change M - a + σ = _; rw [hMn]; ring
    rw [hzn] at hkey
    have := trunc_le (B := B) (le_refl σ)
    linarith

end

end DHK4.Shoulder
