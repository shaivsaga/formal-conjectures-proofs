module

public import DHK4.Cover.WalkAverage

/-! # Three-edge walks: the averaging inequality (24) -/

@[expose] public section

namespace DHK4.Cover.Walk
open DenseHalfK4Free
open scoped BigOperators

variable {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]

theorem P4_lower {x : Fin k → ℝ} (hx : ∀ v, 0 ≤ x v) (he : 0 < ee G x) :
    8 * ee G x ^ 3 ≤ (∑ v, x v) ^ 2 * P4 G x := by
  set e := ee G x with hedef
  set t := ∑ v, x v with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun v _ => hx v
  have h2e : ∑ v, x v * nb G x v = 2 * e := by rw [hedef]; unfold ee; ring
  have htpos : 0 < t := by
    rcases ht0.eq_or_lt with h | h
    · exfalso
      have h0 : ∀ v, x v = 0 := fun v =>
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hx v).mp (ht ▸ h.symm) v (Finset.mem_univ v)
      simp only [h0, zero_mul, Finset.sum_const_zero] at h2e
      linarith
    · exact h
  set a := 2 * e / t with ha
  have hapos : 0 < a := by positivity
  have hat : a * t = 2 * e := by rw [ha]; field_simp
  let l : Fin k → ℝ := fun v => Real.log (nb G x v / a)
  have hterm : ∀ u v, x u * loc G x u v * (1 + l u + l v)
      ≤ x u * loc G x u v * (nb G x u * nb G x v / a ^ 2) := by
    intro u v
    by_cases hz : x u * loc G x u v = 0
    · simp [hz]
    have hu : 0 < x u := lt_of_le_of_ne (hx u) (Ne.symm (left_ne_zero_of_mul hz))
    have hl := loc_adj G (right_ne_zero_of_mul hz)
    have hv : 0 < x v := lt_of_le_of_ne (hx v) (Ne.symm hl.2)
    have pos : ∀ p q, G.Adj p q → 0 < x q → 0 < nb G x p := fun p q hpq hq => by
      have := Finset.single_le_sum (f := fun r => if G.Adj p r then x r else 0)
        (fun r _ => by split_ifs; exacts [hx r, le_rfl]) (Finset.mem_univ q)
      simp only [hpq, ite_true] at this
      exact lt_of_lt_of_le hq this
    have hdu : 0 < nb G x u / a := div_pos (pos u v hl.1 hv) hapos
    have hdv : 0 < nb G x v / a := div_pos (pos v u hl.1.symm hu) hapos
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hx u) (loc_nonneg G hx u v))
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hdu hdv)
    rw [Real.log_mul hdu.ne' hdv.ne'] at h1
    have h2 : nb G x u / a * (nb G x v / a) = nb G x u * nb G x v / a ^ 2 := by
      field_simp
    rw [h2] at h1
    simp only [l]; linarith
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hterm u v
  have hR : ∑ u, ∑ v, x u * loc G x u v * (nb G x u * nb G x v / a ^ 2) = P4 G x / a ^ 2 := by
    unfold P4; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : nb G (fun v => x v * nb G x v) u = ∑ v, if G.Adj u v then x v * nb G x v else 0 := rfl
    rw [e, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold loc
    by_cases h : G.Adj u v
    · simp only [h, ite_true]; ring
    · simp [h]
  have hl1 : ∑ u, ∑ v, x u * loc G x u v * l u = ∑ u, x u * nb G x u * l u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, loc_mass]
  have hl2 : ∑ u, ∑ v, x u * loc G x u v * l v = ∑ u, x u * nb G x u * l u := by
    rw [← hl1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    unfold loc
    by_cases h : G.Adj u v
    · simp only [h, h.symm, ite_true]; ring
    · have h' : ¬ G.Adj v u := fun q => h q.symm
      simp [h, h']
  have hl0 : ∑ u, ∑ v, x u * loc G x u v = 2 * e := by
    rw [← h2e]; exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, loc_mass]
  have hL : ∑ u, ∑ v, x u * loc G x u v * (1 + l u + l v)
      = 2 * e + 2 * ∑ u, x u * nb G x u * l u := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
    rw [hl0, hl1, hl2]; ring
  have hlog : 0 ≤ ∑ u, x u * nb G x u * l u := by
    have h1 : ∀ u, x u * (nb G x u - a) ≤ x u * nb G x u * l u := by
      intro u
      have hn := nb_nonneg G hx u
      rcases hn.eq_or_lt with h | h
      · rw [← h]; nlinarith [mul_nonneg (hx u) hapos.le]
      · have h3 := Real.one_sub_inv_le_log_of_pos (div_pos h hapos)
        have h4 : nb G x u * (1 - (nb G x u / a)⁻¹) = nb G x u - a := by field_simp
        have h5 := mul_le_mul_of_nonneg_left h3 h.le
        rw [h4] at h5
        have := mul_le_mul_of_nonneg_left h5 (hx u)
        simp only [l]; linarith
    have h2 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => h1 u
    have h3 : ∑ u, x u * (nb G x u - a) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [h2e, ← Finset.sum_mul, ← ht]; linarith
    linarith
  rw [hR, hL] at hsum
  have h6 : 2 * e * a ^ 2 ≤ P4 G x := by
    rw [le_div_iff₀ (by positivity)] at hsum
    nlinarith [mul_nonneg hlog (sq_nonneg a)]
  calc 8 * e ^ 3 = 2 * e * (a * t) ^ 2 := by rw [hat]; ring
    _ = t ^ 2 * (2 * e * a ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (sq_nonneg t)

/-- A uniform upper bound on the edges between the two neighbourhoods, averaged over the edges. -/
theorem averaged {x : Fin k → ℝ} (hx : ∀ v, 0 ≤ x v) (hT : TriFreeOn G x) (he : 0 < ee G x) {N : ℝ}
    (hN : ∀ u v, G.Adj u v → x u ≠ 0 → x v ≠ 0 → cr G (loc G x u) (loc G x v) ≤ N) :
    8 * ee G x ^ 2 ≤ (∑ v, x v) ^ 2 * (N + ee G x) := by
  have hK := sum_K G hT
  have hI := I2_nonneg G hx hT
  have hP := P4_lower G hx he
  have h1 : ∑ u, x u * ∑ w, loc G x u w * (ee G x - N)
      ≤ ∑ u, x u * ∑ w, loc G x u w * (ee G x - cr G (loc G x u) (loc G x w)) := by
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : x u = 0
    · simp [hu]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (hx u)
    by_cases hw : loc G x u w = 0
    · simp [hw]
    exact mul_le_mul_of_nonneg_left
      (by linarith [hN u w (loc_adj G hw).1 hu (loc_adj G hw).2]) (loc_nonneg G hx u w)
  have h2 : ∑ u, x u * ∑ w, loc G x u w * (ee G x - N) = 2 * ee G x * (ee G x - N) := by
    simp only [← Finset.sum_mul, ← mul_assoc]; rw [sum_edges]
  rw [h2, hK] at h1
  have h3 : P4 G x ≤ ee G x * (N + ee G x) := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (∑ v, x v))
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

end DHK4.Cover.Walk
