module

public import DHK4.Shoulder.SignPoint

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

theorem high_nn (v : Fin k) : 0 ≤ Sign.high W v := by
  by_cases hv : W.deg v < 1 / 2
  · rw [Sign.high_zero W v hv]
  · rw [Sign.high_eq_weight W v hv]
    exact W.w_nonneg v

theorem signT_eq (v : Fin k) : Sign.T W v = highT W v := Sign.T_eq W v

theorem highT_nn (v : Fin k) : 0 ≤ highT W v := by
  unfold highT
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs with h
  · exact mul_nonneg (W.w_nonneg u) (by linarith [h.2])
  · exact le_rfl

theorem sum_high_Y : ∑ v, Sign.high W v * (W.deg v - 1 / 2) = ZVal W := by
  unfold Sign.high ZVal
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

/-- The sign inequality with an extra integrand `E` of nonpositive high-side integral.
`J ≥ a - s` is the constant in the weighted edge term. -/
theorem joint_sign (hl1 : W.lam < 1) (α β p J : ℝ) (hp : 0 ≤ p)
    (hs : TauGe W (2 * aVal W - J)) (E Tstar : Fin k → ℝ)
    (hE : ∑ v, Sign.high W v * E v ≤ 0)
    (hT : ∀ v, ¬ W.deg v < 1 / 2 → highT W v ≤ Tstar v)
    (hpt : ∀ v, ¬ W.deg v < 1 / 2 →
      let x := degH W v
      let Y := W.deg v - 1 / 2
      let q := x * Y - α * x - β * Y + (2 * α * W.wMass + β * (eps W + GVal W)) / tVal W + E v
      0 < q ∧ 0 < q - (1 + p * Y * (2 * (x - Y) + J)) * Tstar v) : False := by
  have htpos : 0 < tVal W := by unfold tVal; linarith
  let y : Fin k → ℝ := fun v => W.deg v - 1 / 2
  let n : Fin k → ℝ := fun v => degH W v - y v
  let psi : Fin k → ℝ := fun v => degH W v * y v - α * degH W v - β * y v +
    (2 * α * W.wMass + β * (eps W + GVal W)) / tVal W + E v -
    (1 + p * y v * (2 * n v + J)) * highT W v
  have hpsi : ∀ v, ¬ W.deg v < 1 / 2 → 0 < psi v := by
    intro v hv
    obtain ⟨h1, h2⟩ := hpt v hv
    have h3 := hT v hv
    have h4 := highT_nn W v
    by_cases hc : 0 ≤ 1 + p * y v * (2 * n v + J)
    · exact h2.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left h3 hc) _)
    · exact h1.trans_le ((le_sub_self_iff _).mpr
        (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hc).le h4))
  have hex : ∃ v, 0 < Sign.high W v := by
    by_contra hn
    push Not at hn
    have : ∑ v, Sign.high W v ≤ 0 := Finset.sum_nonpos fun v _ => hn v
    rw [Sign.sum_high] at this
    linarith
  have hpos : 0 < ∑ v, Sign.high W v * psi v := by
    obtain ⟨v, hv⟩ := hex
    have hvl : ¬ W.deg v < 1 / 2 := fun h => by
      rw [Sign.high_zero W v h] at hv
      exact lt_irrefl _ hv
    refine Finset.sum_pos' (fun u _ => ?_) ⟨v, Finset.mem_univ _, mul_pos hv (hpsi v hvl)⟩
    by_cases hu : W.deg u < 1 / 2
    · rw [Sign.high_zero W u hu, zero_mul]
    · exact mul_nonneg (high_nn W u) (hpsi u hu).le
  -- the weighted edge term
  let q : Fin k → ℝ := Sign.excess W
  have hq0 : ∀ v, 0 ≤ q v := fun v => by
    change 0 ≤ Sign.high W v * (W.deg v - 1 / 2)
    by_cases hv : W.deg v < 1 / 2
    · rw [Sign.high_zero W v hv, zero_mul]
    · exact mul_nonneg (high_nn W v) (by linarith)
  have hqlow : ∀ v, W.deg v < 1 / 2 → q v = 0 := fun v hv => by
    change Sign.high W v * _ = 0
    rw [Sign.high_zero W v hv, zero_mul]
  let g : Fin k → ℝ := fun v => 2 * n v + J
  have hedge : 0 ≤ ∑ v, (q v * g v) * nb W.G q v := by
    have h2 : (∑ v, (q v * g v) * nb W.G q v) + ∑ v, q v * nb W.G (fun u => q u * g u) v =
        ∑ v, ∑ u, if W.G.Adj v u then q v * q u * (g v + g u) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold nb
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    have h3 := pair_comm W.G (fun u => q u * g u) q
    have h4 : 0 ≤ ∑ v, ∑ u, if W.G.Adj v u then q v * q u * (g v + g u) else 0 := by
      refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => ?_
      split_ifs with ha
      · by_cases hv : W.deg v < 1 / 2
        · rw [hqlow v hv, zero_mul, zero_mul]
        by_cases hu : W.deg u < 1 / 2
        · rw [hqlow u hu, mul_zero, zero_mul]
        refine mul_nonneg (mul_nonneg (hq0 v) (hq0 u)) ?_
        have hm := high_edge_miss_ge W _ hs hv hu ha
        have e1 := degH_add_degL W v
        have e2 := degH_add_degL W u
        change 0 ≤ (2 * (degH W v - (W.deg v - 1 / 2)) + J) +
          (2 * (degH W u - (W.deg u - 1 / 2)) + J)
        unfold missM aVal at hm
        linarith
      · exact le_rfl
    linarith
  have hTq : ∀ v, nb W.G q v = highT W v := fun v => signT_eq W v
  have hsum : ∑ v, Sign.high W v * psi v =
      (∑ v, Sign.high W v * y v * degH W v) - α * (∑ v, Sign.high W v * degH W v) -
      β * (∑ v, Sign.high W v * y v) +
      (2 * α * W.wMass + β * (eps W + GVal W)) / tVal W * (∑ v, Sign.high W v) +
      (∑ v, Sign.high W v * E v) - (∑ v, Sign.high W v * highT W v) -
      p * ∑ v, (q v * g v) * nb W.G q v := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hTq]
    change _ = _ - p * ((Sign.high W v * y v) * g v * highT W v)
    change Sign.high W v * (degH W v * y v - α * degH W v - β * y v +
      (2 * α * W.wMass + β * (eps W + GVal W)) / tVal W + E v -
      (1 + p * y v * g v) * highT W v) = _
    ring
  have hxY : ∑ v, Sign.high W v * highT W v = ∑ v, Sign.high W v * y v * degH W v := by
    have := Sign.sum_T_eq W
    simpa only [signT_eq] using this
  rw [hsum, hxY, Sign.sum_high_degH, sum_high_Y, Sign.sum_high, ← eps_add_G_eq_Z,
    div_mul_cancel₀ _ htpos.ne'] at hpos
  have := mul_nonneg hp hedge
  linarith

/-- The cover number charges every high edge: `∫_H x M ≥ τ w`. -/
theorem edge_extra (z : ℝ) (hs : TauGe W z) :
    z * W.wMass ≤ ∑ v, Sign.high W v * (degH W v * missM W v) := by
  let q : Fin k → ℝ := Sign.high W
  have hqlow : ∀ v, W.deg v < 1 / 2 → q v = 0 := fun v hv => Sign.high_zero W v hv
  have h2 : (∑ v, (q v * missM W v) * nb W.G q v) +
      ∑ v, q v * nb W.G (fun u => q u * missM W u) v =
      ∑ v, ∑ u, if W.G.Adj v u then q v * q u * (missM W v + missM W u) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold nb
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have h3 := pair_comm W.G (fun u => q u * missM W u) q
  have h4 : z * (∑ v, q v * nb W.G q v) ≤
      ∑ v, ∑ u, if W.G.Adj v u then q v * q u * (missM W v + missM W u) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    unfold nb
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with ha
    · by_cases hv : W.deg v < 1 / 2
      · rw [hqlow v hv]; simp
      by_cases hu : W.deg u < 1 / 2
      · rw [hqlow u hu]; simp
      have hm := high_edge_miss_ge W _ hs hv hu ha
      have := mul_le_mul_of_nonneg_left hm (mul_nonneg (high_nn W v) (high_nn W u))
      change z * (q v * q u) ≤ q v * q u * (missM W v + missM W u)
      linarith
    · simp
  have h5 : ∑ v, q v * nb W.G q v = 2 * W.wMass := by
    simp_rw [show ∀ v, nb W.G q v = degH W v from Sign.nb_high W]
    exact Sign.sum_high_degH W
  have h6 : ∑ v, (q v * missM W v) * nb W.G q v =
      ∑ v, Sign.high W v * (degH W v * missM W v) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [show nb W.G q v = degH W v from Sign.nb_high W v]
    ring
  rw [h5] at h4
  linarith

end DHK4.Shoulder
