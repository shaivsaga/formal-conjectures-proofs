module

public import DHK4.Cover.RoundThresh
public import DHK4.Cover.RoundScalar
public import DHK4.Cover.Moment2
public import DHK4.Cover.HalfAvg
public import DHK4.Cover.HighEdge
public import DHK4.Cover.Coords
public import DHK4.Cover.WalkVec

/-! # `rounded_refutes`: the threshold rounding of the fractional high cover -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free Parts Walk
open scoped BigOperators
namespace Round

variable {k : ℕ} (W : WeightedK4Free k)

theorem missM_nonneg (v : Fin k) : 0 ≤ missM W v := by
  unfold missM; rw [← lo_nb]
  exact sub_nonneg.mpr (nb_le_mass W.G (lo_nn W) v)

theorem cr_lo (x : Fin k → ℝ) : cr W.G x (lo W) = W.lam * ∑ v, x v - ∑ v, x v * missM W v := by
  unfold cr missM
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by rw [lo_nb]; ring

/-- §2's estimate for a high profile, averaged over the low vertices. -/
theorem avg_low {z : Fin k → ℝ} (hz : ∀ v, 0 ≤ z v) (hl : 0 < W.lam) :
    ee W.G z ≤ (∑ v, z v) ^ 2 / 4 + (∑ v, z v) / 2 * (∑ v, z v * missM W v) / W.lam := by
  set j := ∑ v, z v with hj
  have h1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (half_avg_pivot W z hz j rfl v) (lo_nn W v)
  rw [← Finset.sum_mul, lo_sum] at h1
  have h2 : ∑ v, lo W v * (j ^ 2 / 4 + j / 2 * (j - nb W.G z v))
      = W.lam * (j ^ 2 / 4) + j / 2 * (W.lam * j - cr W.G (lo W) z) := by
    unfold cr
    rw [← lo_sum W, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h2, cr_comm, cr_lo, ← hj] at h1
  have h3 : j ^ 2 / 4 + j / 2 * (∑ v, z v * missM W v) / W.lam
      = (W.lam * (j ^ 2 / 4) + j / 2 * (∑ v, z v * missM W v)) / W.lam := by field_simp
  rw [h3, le_div_iff₀ hl]
  linarith

end Round

open Round in
theorem rounded_refutes : RoundedRefutesSpec := by
  intro k W B κ B0 hF hI hκ hτ hUc hmass hB0 R A a0 hder hbase hends
  have eR : R = B.U / B.l ^ 2 := rfl
  have eA : A = B.h1 - 1 / 2 := rfl
  have ea : a0 = B.l - 1 / 2 := rfl
  have hE : ∀ b, (b = 0 ∨ b = B0) → X0 A a0 R B0 B.D_hi B.l b < (cExt : ℝ) := hends
  clear hends
  clear_value R A a0
  have hl := hI.h_lo; have hh1 := hI.h_hi; have hlh := hI.h_half
  have hlam : 0 < W.lam := by linarith
  have hu0 : 0 ≤ W.uMass := by rw [← lo_edges]; exact ee_nonneg W.G (lo_nn W)
  have hUU : 0 ≤ B.U := hu0.trans hI.u_hi
  have hR0 : 0 ≤ R := by rw [eR]; positivity
  have huR : W.uMass / W.lam ^ 2 ≤ R := by
    rw [eR]
    exact div_le_div₀ hUU hI.u_hi (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hl 2)
  -- the threshold
  have hmass' : ∑ v, hi W v * min 1 (missM W v / κ) ≤ B0 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) hmass
    unfold hi
    by_cases h : W.deg v < 1 / 2 <;> simp only [h, ite_true, ite_false, not_true_eq_false,
      not_false_eq_true, zero_mul]
  obtain ⟨θ, hθ0, hθ, hθB⟩ := exists_threshold (missM_nonneg W) hκ hmass'
  let S : Fin k → ℝ := fun v => if κ - θ ≤ missM W v then hi W v else 0
  let P : Fin k → ℝ := fun v => if κ - θ ≤ missM W v then 0 else hi W v
  let Z : Fin k → ℝ := fun v => if θ ≤ missM W v then P v else 0
  have S0 : ∀ v, 0 ≤ S v := fun v => by simp only [S]; split_ifs; exacts [hi_nn W v, le_rfl]
  have P0 : ∀ v, 0 ≤ P v := fun v => by simp only [P]; split_ifs; exacts [le_rfl, hi_nn W v]
  have Z0 : ∀ v, 0 ≤ Z v := fun v => by simp only [Z]; split_ifs; exacts [P0 v, le_rfl]
  have ZP : ∀ v, Z v ≤ P v := fun v => by simp only [Z]; split_ifs; exacts [le_rfl, P0 v]
  have SP : ∀ v, S v + P v = hi W v := fun v => by simp only [S, P]; split_ifs <;> ring
  have PH : ∀ v, P v ≤ hi W v := fun v => by linarith [SP v, S0 v]
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ v, S v := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ∑ v, Z v := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ Finset.sum_nonneg fun v _ => S0 v
  have hz0 : 0 ≤ z := hz ▸ Finset.sum_nonneg fun v _ => Z0 v
  have hbz : b + z / 2 ≤ B0 := by
    have e : ∑ v, hi W v * (stp (missM W v) θ + stp (missM W v) (κ - θ)) = 2 * b + z := by
      rw [hb, hz, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [S, Z, P, stp]
      by_cases h1 : κ - θ ≤ missM W v
      · have h2 : θ ≤ missM W v := by linarith
        simp only [h1, h2, ite_true]; ring
      · by_cases h2 : θ ≤ missM W v <;> simp only [h1, h2, ite_true, ite_false] <;> ring
    rw [e] at hθB; linarith
  have hbB : b ≤ B0 := by linarith
  have mP : ∑ v, P v = 1 - W.lam - b := by
    have h1 : ∑ v, S v + ∑ v, P v = tVal W := by
      rw [← hi_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => SP v
    unfold tVal at h1; linarith
  -- edges off the full labels stay inside `Z`
  have hhigh : ∀ v, P v ≠ 0 → ¬ W.deg v < 1 / 2 ∧ missM W v < κ - θ := fun v hv => by
    simp only [P] at hv
    by_cases h1 : κ - θ ≤ missM W v
    · simp [h1] at hv
    · refine ⟨fun h2 => hv ?_, not_le.mp h1⟩
      rw [ite_eq_right h1]; unfold hi; exact ite_eq_left h2
  have hPZ : ee W.G P = ee W.G Z := by
    unfold ee nb
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases huv : W.G.Adj v u
    swap
    · simp [huv]
    by_cases hv : P v = 0
    · have : Z v = 0 := le_antisymm (hv ▸ ZP v) (Z0 v)
      simp [hv, this]
    by_cases hu : P u = 0
    · have : Z u = 0 := le_antisymm (hu ▸ ZP u) (Z0 u)
      simp [hu, this]
    have h1 := hhigh v hv; have h2 := hhigh u hu
    have h3 := high_edge_miss_ge W κ hτ h1.1 h2.1 huv
    have e1 : Z v = P v := ite_eq_left (by linarith [h2.2])
    have e2 : Z u = P u := ite_eq_left (by linarith [h1.2])
    rw [e1, e2]
  -- the two halves
  set α := (1 / 2 - b) / W.lam with hα
  set β := (W.lam - 1 / 2 + b) / W.lam with hβ
  have hαβ : α + β = 1 := by rw [hα, hβ]; field_simp; ring
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hlam.le
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) hlam.le
  have side : ∀ (x : Fin k → ℝ) (r : ℝ), ee W.G (fun v => x v + r * lo W v)
      = ee W.G x + r ^ 2 * W.uMass + r * (W.lam * ∑ v, x v - ∑ v, x v * missM W v) := fun x r => by
    rw [ee_add' W.G x (fun v => r * lo W v), ee_smul, cr_smul_right, cr_lo, lo_edges]
  have cost1 : ee W.G (fun v => S v + α * lo W v) < (cExt : ℝ) := by
    refine lt_of_le_of_lt ?_ hbase
    rw [side S α, ← hb]
    have h1 := clique_bound W S0
    rw [← hb] at h1
    have h2 : κ / 2 * b ≤ ∑ v, S v * missM W v := by
      rw [hb, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : κ - θ ≤ missM W v
      · have := mul_le_mul_of_nonneg_left (by linarith : κ / 2 ≤ missM W v) (S0 v)
        linarith
      · have : S v = 0 := ite_eq_right h
        simp [this]
    have h3 := mul_le_mul_of_nonneg_left
      (by linarith : W.lam * b - ∑ v, S v * missM W v ≤ b * (W.lam - κ / 2)) hα0
    have h4 := full_side hb0 hbB hB0 hR0 hκ hlam hh1 huR rfl hder
    rw [← hα] at h4
    linarith
  have cost2 : ee W.G (fun v => P v + β * lo W v) < (cExt : ℝ) := by
    have hD : ∑ v, hi W v * missM W v ≤ B.D_hi := by rw [high_missing]; exact hI.D_hi
    have hND : ∑ v, P v * missM W v ≤ ∑ v, hi W v * missM W v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (PH v) (missM_nonneg W v)
    have hZN : ∑ v, Z v * missM W v ≤ ∑ v, P v * missM W v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ZP v) (missM_nonneg W v)
    have hN0 : 0 ≤ ∑ v, Z v * missM W v :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Z0 v) (missM_nonneg W v)
    have hD0 : 0 ≤ B.D_hi := by linarith
    refine lt_of_le_of_lt ?_ (X0_lt (by linarith) hR0 hD0 (by linarith : 0 < B.l) hb0 hbB
      (hE 0 (Or.inl rfl)) (hE B0 (Or.inr rfl)))
    rw [side P β, hPZ, mP]
    have h1 := avg_low W Z0 hlam
    rw [← hz] at h1
    have h2 := rest_side (A := A) (a0 := a0) (a := W.lam - 1 / 2) (N' := ∑ v, P v * missM W v)
      (by linarith) (by linarith) (by linarith) hb0 hz0 hbz hN0 hZN (by linarith : _ ≤ B.D_hi)
      (by linarith : 0 < B.l) hl hR0 huR
    rw [← hβ] at h2
    have e : (1:ℝ) / 2 - (W.lam - 1 / 2) - b = 1 - W.lam - b := by ring
    rw [e] at h2
    linarith
  obtain ⟨M0, hM0, hFM⟩ := hF
  have hrest : (fun v => W.w v - (S v + α * lo W v)) = fun v => P v + β * lo W v := by
    funext v
    rw [← split W v, ← SP v, show β = 1 - α by linarith]; ring
  have h1 := WeightedK4Free.FailsAt.profile hFM (x := fun v => S v + α * lo W v)
    (fun v => add_nonneg (S0 v) (mul_nonneg hα0 (lo_nn W v)))
    (fun v => by
      have h2 := congrFun hrest v
      have h3 := add_nonneg (P0 v) (mul_nonneg hβ0 (lo_nn W v))
      linarith)
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, lo_sum, ← hb, hα]; field_simp; ring)
  rw [hrest] at h1
  exact absurd h1 (not_le.mpr ((max_lt cost1 cost2).trans hM0))

end DHK4.Cover
