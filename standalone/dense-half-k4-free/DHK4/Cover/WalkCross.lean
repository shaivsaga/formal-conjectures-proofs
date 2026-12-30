module

public import DHK4.Cover.WalkHalf
public import DHK4.Cover.WalkContinuity
public import DHK4.Cover.WalkP4

/-! # The continuous two-half walk and the crossing inequality (23) -/

@[expose] public section

namespace DHK4.Cover.Walk
open DenseHalfK4Free
open scoped BigOperators

variable {k : ℕ}

theorem Tp_zero {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (I L : Fin k → ℝ) {p : ℝ} (hp : 0 ≤ p) (v : Fin k) :
    Tp b κ I L 0 p v = 0 := by
  unfold Tp
  rw [zero_div, min_eq_left hp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hκ)]
  ring

theorem crossing {W : WeightedK4Free k} {R : SimpleGraph (Fin k)} [DecidableRel R.Adj]
    {H L I : Fin k → ℝ} {h b κ μ η A c : ℝ} (hF : W.FailsStrict c)
    (S : Setup W.G R H L I h b κ μ η A c) (hw : ∀ v, H v + L v = W.w v) {A1 A2 Q : Fin k → ℝ}
    (a1 : ∀ v, 0 ≤ A1 v) (a2 : ∀ v, 0 ≤ A2 v) (q0 : ∀ v, 0 ≤ Q v)
    (hsum : ∀ v, A1 v + A2 v + Q v = H v) (i1 : ee R A1 = 0) (i2 : ee R A2 = 0) :
    cr R A1 A2 ≤ ee W.G L + cr W.G H L + ee W.G H - 4 * c - A + PP μ η A c := by
  obtain ⟨M0, hM0, hFM⟩ := hF
  have hb := S.bpos; have hκ := S.κpos; have hhalf := S.hhalf
  have L0 : ∀ v, 0 ≤ L v := fun v => (S.I0 v).trans (S.IL v)
  have hm : ∑ v, A1 v + ∑ v, A2 v + ∑ v, Q v = 1 - h := by
    rw [← S.mH, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hsum v
  have s1 : 0 ≤ ∑ v, A1 v := Finset.sum_nonneg fun v _ => a1 v
  have s2 : 0 ≤ ∑ v, A2 v := Finset.sum_nonneg fun v _ => a2 v
  have s3 : 0 ≤ ∑ v, Q v := Finset.sum_nonneg fun v _ => q0 v
  let zz : ℝ → ℝ := fun θ => 1 / 2 - ∑ v, A1 v - θ * ∑ v, Q v - θ * h
  have hzz : ∀ θ, zz θ = 1 / 2 - ∑ v, A1 v - θ * ∑ v, Q v - θ * h := fun θ => rfl
  have hzz' : ∀ θ, -zz θ = 1 / 2 - ∑ v, A2 v - (1 - θ) * ∑ v, Q v - (1 - θ) * h := fun θ => by
    rw [hzz]; linarith
  let X1 : ℝ → Fin k → ℝ := fun θ v => (A1 v + θ * Q v)
    + (θ * L v + Tp b κ I L (max 0 (zz θ)) (1 - θ) v - Tp b κ I L (max 0 (-zz θ)) θ v)
  let X2 : ℝ → Fin k → ℝ := fun θ v => (A2 v + (1 - θ) * Q v)
    + ((1 - θ) * L v - Tp b κ I L (max 0 (zz θ)) (1 - θ) v + Tp b κ I L (max 0 (-zz θ)) θ v)
  have hX : ∀ θ v, X1 θ v + X2 θ v = W.w v := fun θ v => by
    simp only [X1, X2]; rw [← hw v, ← hsum v]; ring
  have hmass : ∀ θ, ∑ v, X1 θ v = 1 / 2 := fun θ => by
    simp only [X1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Tp_mass S, Tp_mass S, S.mL]
    have e : max 0 (zz θ) - max 0 (-zz θ) = zz θ := by
      rcases le_total 0 (zz θ) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have := hzz θ
    linarith
  set X := ee W.G L + cr W.G H L + ee W.G H - 4 * c - A - cr R A1 A2 + PP μ η A c with hXdef
  have hall : ∀ θ, 0 ≤ θ → θ ≤ 1 → (∀ v, 0 ≤ X1 θ v) ∧ (∀ v, 0 ≤ X2 θ v) ∧
      (1 - θ) * ee W.G (X1 θ) + θ * ee W.G (X2 θ) ≤ c + θ * (1 - θ) * X := by
    intro θ h0 h1
    have hp : 0 ≤ 1 - θ := by linarith
    rcases le_total 0 (zz θ) with hz | hz
    · have e1 : X1 θ = fun v => (A1 v + θ * Q v) + (θ * L v + Tp b κ I L (zz θ) (1 - θ) v) := by
        funext v; simp only [X1]
        rw [max_eq_right hz, max_eq_left (by linarith : -zz θ ≤ 0), Tp_zero hb.le hκ.le I L h0, sub_zero]
      have e2 : X2 θ = fun v => (A2 v + (1 - θ) * Q v) + ((1 - θ) * L v - Tp b κ I L (zz θ) (1 - θ) v) := by
        funext v; simp only [X2]
        rw [max_eq_right hz, max_eq_left (by linarith : -zz θ ≤ 0), Tp_zero hb.le hκ.le I L h0, add_zero]
      have hzh : zz θ ≤ (1 - θ) * h := by
        have := mul_nonneg h0 s3; rw [hzz]; linarith
      refine ⟨fun v => ?_, fun v => ?_, ?_⟩
      · rw [e1]
        exact add_nonneg (add_nonneg (a1 v) (mul_nonneg h0 (q0 v)))
          (add_nonneg (mul_nonneg h0 (L0 v)) (Tp_nonneg S hz hp v))
      · rw [e2]
        exact add_nonneg (add_nonneg (a2 v) (mul_nonneg hp (q0 v))) (sub_nonneg.mpr (Tp_le S hp hzh v))
      · rw [e1, e2]
        exact side S a1 a2 q0 hsum i1 i2 h0 h1 hz (hzz θ)
    · have hz' : 0 ≤ -zz θ := by linarith
      have e1 : X1 θ = fun v => (A1 v + θ * Q v) + (θ * L v - Tp b κ I L (-zz θ) θ v) := by
        funext v; simp only [X1]
        rw [max_eq_left hz, max_eq_right hz', Tp_zero hb.le hκ.le I L hp, add_zero]
      have e2 : X2 θ = fun v => (A2 v + (1 - θ) * Q v) + ((1 - θ) * L v + Tp b κ I L (-zz θ) θ v) := by
        funext v; simp only [X2]
        rw [max_eq_left hz, max_eq_right hz', Tp_zero hb.le hκ.le I L hp, sub_zero]
      have hzh : -zz θ ≤ θ * h := by
        have := mul_le_mul_of_nonneg_right h1 s3; rw [hzz]; linarith
      refine ⟨fun v => ?_, fun v => ?_, ?_⟩
      · rw [e1]
        exact add_nonneg (add_nonneg (a1 v) (mul_nonneg h0 (q0 v))) (sub_nonneg.mpr (Tp_le S h0 hzh v))
      · rw [e2]
        exact add_nonneg (add_nonneg (a2 v) (mul_nonneg hp (q0 v)))
          (add_nonneg (mul_nonneg hp (L0 v)) (Tp_nonneg S hz' h0 v))
      · rw [e1, e2]
        have hs := side S a2 a1 q0 (fun v => by rw [← hsum v]; ring) i2 i1 hp (by linarith : 1 - θ ≤ 1)
          hz' (hzz' θ)
        simp only [sub_sub_cancel] at hs
        rw [cr_comm R A2 A1] at hs
        linarith
  have hbad : ∀ θ, θ ∈ Set.Icc (0:ℝ) 1 → c < max (ee W.G (X1 θ)) (ee W.G (X2 θ)) := by
    intro θ hθ
    obtain ⟨g1, g2, _⟩ := hall θ hθ.1 hθ.2
    have h3 := WeightedK4Free.FailsAt.profile hFM g1 (fun v => by linarith [hX θ v, g2 v]) (hmass θ)
    have e : (fun v => W.w v - X1 θ v) = X2 θ := funext fun v => by linarith [hX θ v]
    rw [e] at h3
    linarith
  have hc1 : Continuous fun θ => ee W.G (X1 θ) := by
    apply continuous_ee W.G
    intro v
    simp only [X1, Tp, zz]
    fun_prop
  have hc2 : Continuous fun θ => ee W.G (X2 θ) := by
    apply continuous_ee W.G
    intro v
    simp only [X2, Tp, zz]
    fun_prop
  have hst : ee W.G (X1 0) ≤ c := by have := (hall 0 le_rfl zero_le_one).2.2; linarith
  have hen : ee W.G (X2 1) ≤ c := by have := (hall 1 zero_le_one le_rfl).2.2; linarith
  obtain ⟨θ, hθ, heq, hlt⟩ := interior_crossing hc1.continuousOn hc2.continuousOn hst hen hbad
  have hfin := (hall θ hθ.1.le hθ.2.le).2.2
  rw [← heq] at hfin
  have h2 : 0 < θ * (1 - θ) * X := by linarith
  have h3 : 0 < X := pos_of_mul_pos_right h2 (mul_nonneg hθ.1.le (by linarith [hθ.2]))
  rw [hXdef] at h3
  linarith

/-- (24): the crossing inequality averaged over the retained edges. -/
theorem walk_average {W : WeightedK4Free k} {R : SimpleGraph (Fin k)} [DecidableRel R.Adj]
    {H L I : Fin k → ℝ} {h b κ μ η A c : ℝ} (hF : W.FailsStrict c)
    (S : Setup W.G R H L I h b κ μ η A c) (hw : ∀ v, H v + L v = W.w v) (hT : TriFreeOn R H)
    (he : 0 < ee R H) :
    8 * ee R H ^ 2 ≤ (1 - h) ^ 2 *
      (ee W.G L + cr W.G H L + ee W.G H - 4 * c - A + PP μ η A c + ee R H) := by
  rw [← S.mH]
  refine averaged R S.H0 hT he fun u v huv hu hv => ?_
  have hind : ∀ y : Fin k, H y ≠ 0 → ee R (loc R H y) = 0 := fun y hy =>
    ee_zero R fun p q hp hq hpq =>
      hT y p q hy (loc_adj R hp).2 (loc_adj R hq).2 (loc_adj R hp).1 (loc_adj R hq).1 hpq
  exact crossing hF S hw (Q := fun z => H z - loc R H u z - loc R H v z)
    (loc_nonneg R S.H0 u) (loc_nonneg R S.H0 v) (rest_nonneg R S.H0 hT hu hv huv)
    (fun z => by ring) (hind u hu) (hind v hv)

end DHK4.Cover.Walk
