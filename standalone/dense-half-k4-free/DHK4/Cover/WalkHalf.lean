module

public import DHK4.Cover.WalkScalar
public import DHK4.Cover.WalkAverage

/-! # One side of the two-half walk, and the crossing (23) -/

@[expose] public section

namespace DHK4.Cover.Walk
open DenseHalfK4Free
open scoped BigOperators

variable {k : ℕ}

/-- Low mass `z` taken first from `I` (mass `b`), then from `L - I` (mass `κ`), scaled by `p`. -/
noncomputable def Tp (b κ : ℝ) (I L : Fin k → ℝ) (z p : ℝ) (v : Fin k) : ℝ :=
  min (z / b) p * I v + max 0 ((z - b * p) / κ) * (L v - I v)

/-- The data of the walk: `R` is the retained graph, `I` an independent part of the low profile `L`. -/
structure Setup (G R : SimpleGraph (Fin k)) [DecidableRel G.Adj] [DecidableRel R.Adj]
    (H L I : Fin k → ℝ) (h b κ μ η A c : ℝ) : Prop where
  le : ∀ x y, R.Adj x y → G.Adj x y
  H0 : ∀ v, 0 ≤ H v
  I0 : ∀ v, 0 ≤ I v
  IL : ∀ v, I v ≤ L v
  mH : ∑ v, H v = 1 - h
  mL : ∑ v, L v = h
  mI : ∑ v, I v = b
  bpos : 0 < b
  κpos : 0 < κ
  hbκ : b + κ = h
  hhalf : 1 / 2 < h
  hone : h < 1
  indep : ee G I = 0
  hμ : μ = ∑ v, H v * (1 - nb G I v / b)
  hA : A = ee G H - ee R H
  net : ∀ P : Fin k → ℝ, (∀ v, 0 ≤ P v) → (∀ v, P v ≤ H v) →
    2 * (ee G P - ee R P - (1 - μ) * (∑ v, P v * (1 - nb G I v / b)) / 4) ≤ η
  hz0 : 0 < (4 * c - 1 / 4) / 2 - η
  hAc : A ≤ c
  outer : b < 1 / 2 → ∃ d Q : ℝ, 0 ≤ d ∧ d ≤ b - 1 / 4 ∧
    (4 * c - 1 / 4) / 2 + (∑ v, H v * (h - nb G L v)) ≤ d / 2 ∧ ee G L / (2 * κ) ≤ Q ∧
    max 0 (Q - d) ^ 2 ≤ d ^ 2 + (4 * c - 1 / 4) / 4 - A

/-- The constant `Π`. -/
noncomputable def PP (μ η A c : ℝ) : ℝ :=
  2 * A + μ ^ 2 / 4 + RR (μ * (1 - μ) / 4 - A + η) ((4 * c - 1 / 4) / 2 - η)

variable {G R : SimpleGraph (Fin k)} [DecidableRel G.Adj] [DecidableRel R.Adj]
  {H L I : Fin k → ℝ} {h b κ μ η A c : ℝ}

theorem Setup.B1_nonneg (S : Setup G R H L I h b κ μ η A c) :
    0 ≤ μ * (1 - μ) / 4 - A + η ∧ 0 ≤ A := by
  have h1 := S.net H S.H0 fun v => le_rfl
  rw [← S.hμ, ← S.hA] at h1
  have h2 : 0 ≤ A := by
    rw [S.hA]; exact sub_nonneg.mpr (ee_le_of_sub G R S.le S.H0)
  refine ⟨?_, h2⟩
  have h3 := S.net (fun _ => 0) (fun _ => le_rfl) S.H0
  have e1 : ee G (fun _ : Fin k => (0:ℝ)) = 0 := by unfold ee; simp
  have e2 : ee R (fun _ : Fin k => (0:ℝ)) = 0 := by unfold ee; simp
  rw [e1, e2] at h3
  simp only [zero_mul, Finset.sum_const_zero] at h3
  linarith

theorem Tp_mass (S : Setup G R H L I h b κ μ η A c) (z p : ℝ) :
    ∑ v, Tp b κ I L z p v = z := by
  have hb := S.bpos; have hκ := S.κpos
  unfold Tp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, S.mI, S.mL]
  have e : h - b = κ := by linarith [S.hbκ]
  rw [e]
  rcases le_total z (b * p) with h1 | h1
  · rw [min_eq_left (by rw [div_le_iff₀ hb]; linarith),
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le)]
    field_simp; ring
  · rw [min_eq_right (by rw [le_div_iff₀ hb]; linarith), max_eq_right (div_nonneg (by linarith) hκ.le)]
    field_simp; ring

theorem Tp_nonneg (S : Setup G R H L I h b κ μ η A c) {z p : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (v : Fin k) :
    0 ≤ Tp b κ I L z p v :=
  add_nonneg (mul_nonneg (le_min (div_nonneg hz S.bpos.le) hp) (S.I0 v))
    (mul_nonneg (le_max_left _ _) (sub_nonneg.mpr (S.IL v)))

theorem Tp_le (S : Setup G R H L I h b κ μ η A c) {z p : ℝ} (hp : 0 ≤ p) (hzp : z ≤ p * h) (v : Fin k) :
    Tp b κ I L z p v ≤ p * L v := by
  have h1 : max 0 ((z - b * p) / κ) ≤ p := by
    refine max_le hp ?_
    rw [div_le_iff₀ S.κpos]
    have := S.hbκ; subst this; linarith
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (z / b) p) (S.I0 v)
  have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (S.IL v))
  unfold Tp; linarith

/-- The identity (22), before the low vector is specialised. -/
theorem split_identity (G R : SimpleGraph (Fin k)) [DecidableRel G.Adj] [DecidableRel R.Adj]
    {H L A1 A2 Q T : Fin k → ℝ} (θ : ℝ) (hsum : ∀ v, A1 v + A2 v + Q v = H v)
    (i1 : ee R A1 = 0) (i2 : ee R A2 = 0) :
    (1 - θ) * ee G (fun v => (A1 v + θ * Q v) + (θ * L v + T v))
      + θ * ee G (fun v => (A2 v + (1 - θ) * Q v) + ((1 - θ) * L v - T v))
    = θ * (1 - θ) * (ee G L + cr G H L + ee R H - cr R A1 A2)
      + (1 - θ) * (ee G (fun v => A1 v + θ * Q v) - ee R (fun v => A1 v + θ * Q v))
      + θ * (ee G (fun v => A2 v + (1 - θ) * Q v) - ee R (fun v => A2 v + (1 - θ) * Q v))
      + ee G T + (1 - θ) * cr G (fun v => A1 v + θ * Q v) T
      - θ * cr G (fun v => A2 v + (1 - θ) * Q v) T := by
  have eH : H = fun v => (A1 v + A2 v) + Q v := funext fun v => (hsum v).symm
  rw [eH, ee_add' G (fun v => A1 v + θ * Q v), ee_add' G (fun v => A2 v + (1 - θ) * Q v),
    ee_add' G (fun v => θ * L v) T, ee_sub' G (fun v => (1 - θ) * L v) T,
    cr_add_right G (fun v => θ * L v) T, cr_sub_right G (fun v => (1 - θ) * L v) T,
    ee_add' R A1 (fun v => θ * Q v), ee_add' R A2 (fun v => (1 - θ) * Q v),
    ee_add' R (fun v => A1 v + A2 v) Q, ee_add' R A1 A2, i1, i2]
  simp only [ee_smul, cr_smul_right, cr_smul_left, cr_add_left]
  rw [cr_comm G T L]
  ring

/-- One side of the walk (`λ ≤ 0`): the weighted cost of the two halves. -/
theorem side (S : Setup G R H L I h b κ μ η A c) {A1 A2 Q : Fin k → ℝ}
    (a1 : ∀ v, 0 ≤ A1 v) (a2 : ∀ v, 0 ≤ A2 v) (q0 : ∀ v, 0 ≤ Q v)
    (hsum : ∀ v, A1 v + A2 v + Q v = H v) (i1 : ee R A1 = 0) (i2 : ee R A2 = 0)
    {θ z : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hz : 0 ≤ z)
    (hzd : z = 1 / 2 - ∑ v, A1 v - θ * ∑ v, Q v - θ * h) :
    (1 - θ) * ee G (fun v => (A1 v + θ * Q v) + (θ * L v + Tp b κ I L z (1 - θ) v))
      + θ * ee G (fun v => (A2 v + (1 - θ) * Q v) + ((1 - θ) * L v - Tp b κ I L z (1 - θ) v))
    ≤ c + θ * (1 - θ) * (ee G L + cr G H L + ee G H - 4 * c - A - cr R A1 A2 + PP μ η A c) := by
  have hb := S.bpos; have hκ := S.κpos; have hbκ := S.hbκ; have hhalf := S.hhalf
  have hp : 0 ≤ 1 - θ := by linarith
  have hm : ∑ v, A1 v + ∑ v, A2 v + ∑ v, Q v = 1 - h := by
    rw [← S.mH, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hsum v
  have s1 : 0 ≤ ∑ v, A1 v := Finset.sum_nonneg fun v _ => a1 v
  have s2 : 0 ≤ ∑ v, A2 v := Finset.sum_nonneg fun v _ => a2 v
  have s3 : 0 ≤ ∑ v, Q v := Finset.sum_nonneg fun v _ => q0 v
  have hz2 : z ≤ (1 - θ) / 2 := by
    have g1 := mul_nonneg s1 hp
    have g2 : 0 ≤ θ * (1 / 2 - ∑ v, A2 v) := mul_nonneg h0 (by linarith)
    have e : ∑ v, Q v = 1 - h - ∑ v, A1 v - ∑ v, A2 v := by linarith
    rw [hzd, e]; linarith
  have hzh : z ≤ (1 - θ) * h := by nlinarith
  set T := Tp b κ I L z (1 - θ) with hT
  have mT : ∑ v, T v = z := Tp_mass S z (1 - θ)
  have T0 : ∀ v, 0 ≤ T v := Tp_nonneg S hz hp
  have TL : ∀ v, T v ≤ (1 - θ) * L v := Tp_le S hp hzh
  rw [split_identity G R θ hsum i1 i2]
  set U1 : Fin k → ℝ := fun v => A1 v + θ * Q v with hU1
  set U2 : Fin k → ℝ := fun v => A2 v + (1 - θ) * Q v with hU2
  have u1 : ∀ v, 0 ≤ U1 v := fun v => add_nonneg (a1 v) (mul_nonneg h0 (q0 v))
  have u2 : ∀ v, 0 ≤ U2 v := fun v => add_nonneg (a2 v) (mul_nonneg hp (q0 v))
  have hU : ∀ v, U1 v + U2 v = H v := fun v => by simp only [hU1, hU2]; rw [← hsum v]; ring
  have u1H : ∀ v, U1 v ≤ H v := fun v => by linarith [hU v, u2 v]
  have u2H : ∀ v, U2 v ≤ H v := fun v => by linarith [hU v, u1 v]
  have mU1 : ∑ v, U1 v = 1 / 2 - θ * h - z := by
    simp only [hU1]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  have mU2 : ∑ v, U2 v = 1 / 2 - (1 - θ) * h + z := by
    have : ∑ v, U1 v + ∑ v, U2 v = 1 - h := by
      rw [← S.mH, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hU v
    linarith
  set d1 := ee G U1 - ee R U1 with hd1
  set d2 := ee G U2 - ee R U2 with hd2
  have hd10 : 0 ≤ d1 := sub_nonneg.mpr (ee_le_of_sub G R S.le u1)
  have hd20 : 0 ≤ d2 := sub_nonneg.mpr (ee_le_of_sub G R S.le u2)
  have hd12 : d1 + d2 ≤ A := by rw [S.hA]; exact loss_split G R S.le u1 u2 hU
  -- the missed mass of `T`
  have hcr : ∀ U : Fin k → ℝ, cr G U T = z * ∑ v, U v - ∑ v, U v * (z - nb G T v) := fun U => by
    unfold cr; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hcr U1, hcr U2, mU1, mU2]
  obtain ⟨hB0, hA0⟩ := S.B1_nonneg
  have hRP := (RR_facts hB0 S.hz0).1
  have hRA : ee R H = ee G H - A := by rw [S.hA]; ring
  rw [hRA]
  rcases le_or_gt z (b * (1 - θ)) with hin | hout
  · -- inner part
    have hTI : ∀ v, T v = z / b * I v := fun v => by
      rw [hT]; unfold Tp
      rw [min_eq_left (by rw [div_le_iff₀ hb]; linarith),
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le)]
      ring
    have hTe : ee G T = 0 := by rw [funext hTI, ee_smul, S.indep, mul_zero]
    have hmiss : ∀ U : Fin k → ℝ, ∑ v, U v * (z - nb G T v) = z * ∑ v, U v * (1 - nb G I v / b) := fun U => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [funext hTI, nb_smul]; field_simp
    rw [hmiss, hmiss, hTe]
    have hI1 : ∀ v, 0 ≤ 1 - nb G I v / b := fun v => by
      have := nb_le_mass G S.I0 v
      rw [S.mI] at this
      have := (div_le_one hb).mpr this
      linarith
    have hmm : ∑ v, U1 v * (1 - nb G I v / b) + ∑ v, U2 v * (1 - nb G I v / b) = μ := by
      rw [S.hμ, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [← hU v]; ring
    have n1 := S.net U1 u1 u1H
    have n2 := S.net U2 u2 u2H
    have key := inner_quad (z := z) h0 h1 (Finset.sum_nonneg fun v _ => mul_nonneg (u1 v) (hI1 v))
      (Finset.sum_nonneg fun v _ => mul_nonneg (u2 v) (hI1 v)) hmm hd12 n1 n2 rfl hB0 rfl S.hz0
    unfold PP
    linarith
  · -- outer part
    have hppos : 0 < 1 - θ := by
      have : 0 ≤ b * (1 - θ) := mul_nonneg hb.le hp
      linarith
    have hb2 : b < 1 / 2 := by
      by_contra hn; push Not at hn
      have := mul_le_mul_of_nonneg_right hn hp
      linarith
    obtain ⟨d, q, o1, o2, o3, o4, o5⟩ := S.outer hb2
    set g := (z - b * (1 - θ)) / κ with hg
    have hg0 : 0 ≤ g := div_nonneg (by linarith) hκ.le
    have hgp : g ≤ 1 - θ := by
      rw [hg, div_le_iff₀ hκ]; subst hbκ; linarith
    have hTI : ∀ v, T v = (1 - θ) * I v + g * (L v - I v) := fun v => by
      rw [hT]; unfold Tp
      rw [min_eq_right (by rw [le_div_iff₀ hb]; linarith), max_eq_right hg0]
    have hLI : ∀ v, 0 ≤ L v - I v := fun v => sub_nonneg.mpr (S.IL v)
    have hTe : ee G T ≤ (1 - θ) * g * ee G L := by
      have eL : ee G L = ee G (fun v => L v - I v) + cr G I (fun v => L v - I v) := by
        have h9 := ee_add' G I (fun v => L v - I v)
        rw [S.indep] at h9
        have : (fun v => I v + (L v - I v)) = L := funext fun v => by ring
        rw [this] at h9; linarith
      rw [funext hTI, ee_add' G (fun v => (1 - θ) * I v), ee_smul, ee_smul, cr_smul_left, cr_smul_right,
        S.indep, eL]
      have := mul_nonneg (mul_nonneg hg0 (sub_nonneg.mpr hgp)) (ee_nonneg G hLI)
      linarith
    have hs1 : 0 ≤ ∑ v, U1 v * (z - nb G T v) := Finset.sum_nonneg fun v _ => by
      have := nb_le_mass G T0 v
      rw [mT] at this
      exact mul_nonneg (u1 v) (by linarith)
    have hs2 : ∑ v, U2 v * (z - nb G T v) ≤ (1 - θ) * ∑ v, H v * (h - nb G L v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have g1 := nb_le_mass G (x := fun v => (1 - θ) * L v - T v) (fun v => sub_nonneg.mpr (TL v)) v
      rw [nb_sub, nb_smul, Finset.sum_sub_distrib, ← Finset.mul_sum, S.mL, mT] at g1
      have g2 : 0 ≤ h - nb G L v := by
        have := nb_le_mass G (fun v => (S.I0 v).trans (S.IL v)) v
        rw [S.mL] at this; linarith
      have g3 := mul_le_mul_of_nonneg_left
        (by linarith : z - nb G T v ≤ (1 - θ) * (h - nb G L v)) (u2 v)
      have g4 := mul_le_mul_of_nonneg_right (u2H v) (mul_nonneg hp g2)
      linarith
    have hPA : 2 * A ≤ PP μ η A c := by unfold PP; linarith [sq_nonneg μ]
    have key := outer_quad h0 h1 hκ hout hb.le hd10 hd20 hd12 hPA S.hAc hz2 o1 o2 o3 o4 o5 hTe hs1 hs2
    linarith

end DHK4.Cover.Walk
