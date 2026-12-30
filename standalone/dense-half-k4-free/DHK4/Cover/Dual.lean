module

public import DHK4.Cover.SignHelpers

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace DHK4.Cover

open DenseHalfK4Free
open DHK4.Cover.Sign
open scoped BigOperators

 theorem sign_leaf_false : SignLeafFalseSpec := by
  intro k W B α β p_mul γ Tstar φ hF hB hα hβ hp hφ hγ hT0 hTle hpoint
  let psi : Fin k → ℝ := fun v =>
    (degH W v) * (W.deg v - 1 / 2) - α * degH W v -
      β * (W.deg v - 1 / 2) + γ -
      (1 + p_mul * (W.deg v - 1 / 2) *
        φ (2 * (degH W v - (W.deg v - 1 / 2)) +
          (B.h1 - 1 / 2) - B.s)) * Sign.T W v
  have hTnon : ∀ v, ¬ W.deg v < 1 / 2 → 0 ≤ Sign.T W v := by
    intro v hv
    rw [Sign.T_eq]
    apply Finset.sum_nonneg
    intro u hu
    split_ifs with hh
    · exact mul_nonneg (W.w_nonneg u) (by linarith [hh.2])
    · exact le_rfl
  have hTle' : ∀ v, ¬ W.deg v < 1 / 2 → Sign.T W v ≤ Tstar v := by
    intro v hv
    rw [Sign.T_eq]
    exact hTle v hv
  have hpsi : ∀ v, ¬ W.deg v < 1 / 2 → 0 < psi v := by
    intro v hv
    have hpv := hpoint v hv
    dsimp at hpv
    have ht0 := hTnon v hv
    have htt := hTle' v hv
    dsimp [psi]
    by_cases hc : 0 ≤ 1 + p_mul * (W.deg v - 1 / 2) *
        φ (2 * (degH W v - (W.deg v - 1 / 2)) + (B.h1 - 1 / 2) - B.s)
    · nlinarith [hpv.2]
    · nlinarith [hpv.1]
  have hhigh_nonneg : ∀ v, 0 ≤ Sign.high W v := by
    intro v
    by_cases hv : W.deg v < 1 / 2
    · rw [Sign.high_zero W v hv]
    · rw [Sign.high_eq_weight W v hv]
      exact W.w_nonneg v
  have htpos : 0 < tVal W := by
    have hl : W.lam < 1 := lt_of_le_of_lt hB.h_hi hB.h_lt_one
    unfold tVal
    linarith
  have hex : ∃ v, 0 < Sign.high W v := by
    by_contra hn
    have hn' : ∀ v, ¬ 0 < Sign.high W v := by
      intro v hv
      exact hn ⟨v, hv⟩
    have hz : ∀ v, Sign.high W v = 0 := by
      intro v
      apply le_antisymm
      · exact le_of_not_gt (hn' v)
      · exact hhigh_nonneg v
    have hs := Sign.sum_high W
    have hs0 : (∑ v, Sign.high W v) = 0 := by simp [hz]
    rw [hs0] at hs
    linarith
  have hterm : ∀ v, 0 ≤ Sign.high W v * psi v := by
    intro v
    by_cases hv : W.deg v < 1 / 2
    · rw [Sign.high_zero W v hv]
      simp
    · exact mul_nonneg (hhigh_nonneg v) (le_of_lt (hpsi v hv))
  have hsum_pos : 0 < ∑ v, Sign.high W v * psi v := by
    rcases hex with ⟨v, hv⟩
    have hvl : ¬ W.deg v < 1 / 2 := by
      intro h
      rw [Sign.high_zero W v h] at hv
      linarith
    apply Finset.sum_pos' (fun i _ => hterm i)
    exact ⟨v, Finset.mem_univ _, mul_pos hv (hpsi v hvl)⟩
  have hsum_high : ∑ v, Sign.high W v = tVal W := Sign.sum_high W
  have hsum_degH : ∑ v, Sign.high W v * degH W v = 2 * W.wMass :=
    Sign.sum_high_degH W
  have hsum_Y : ∑ v, Sign.high W v * (W.deg v - 1 / 2) = ZVal W := by
    unfold Sign.high ZVal
    apply Finset.sum_congr rfl
    intro v hv
    by_cases h : W.deg v < 1 / 2 <;> simp [h]
  have hsum_xY : ∑ v, Sign.high W v * (W.deg v - 1 / 2) * degH W v =
      ∑ v, Sign.high W v * Sign.T W v := by
    exact (Sign.sum_T_eq W).symm
  have hφterm : 0 ≤ ∑ v, Sign.high W v * (W.deg v - 1 / 2) *
      φ (2 * (degH W v - (W.deg v - 1 / 2)) + (B.h1 - 1 / 2) - B.s) *
      Sign.T W v := by
    exact Sign.phi_term_nonneg W B φ hB hφ
  have hφterm_p : 0 ≤ p_mul * (∑ v, Sign.high W v * (W.deg v - 1 / 2) *
      φ (2 * (degH W v - (W.deg v - 1 / 2)) + (B.h1 - 1 / 2) - B.s) *
      Sign.T W v) := mul_nonneg hp hφterm
  have hγ : γ * tVal W ≤ 2 * α * W.wMass + β * ZVal W := by
    have := (le_div_iff₀ htpos).mp hγ
    nlinarith
  have hident :
      (∑ v, Sign.high W v * psi v) =
        (∑ v, Sign.high W v * (W.deg v - 1 / 2) * degH W v) -
          α * (∑ v, Sign.high W v * degH W v) -
          β * (∑ v, Sign.high W v * (W.deg v - 1 / 2)) +
          γ * (∑ v, Sign.high W v) -
          (∑ v, Sign.high W v * Sign.T W v) -
          p_mul * (∑ v, Sign.high W v * (W.deg v - 1 / 2) *
            φ (2 * (degH W v - (W.deg v - 1 / 2)) + (B.h1 - 1 / 2) - B.s) *
            Sign.T W v) := by
    have hpt :
        (∑ v, Sign.high W v * psi v) =
          ∑ v, (Sign.high W v * (W.deg v - 1 / 2) * degH W v -
            α * (Sign.high W v * degH W v) -
            β * (Sign.high W v * (W.deg v - 1 / 2)) +
            γ * Sign.high W v -
            Sign.high W v * Sign.T W v -
            p_mul * (Sign.high W v * (W.deg v - 1 / 2) *
              φ (2 * (degH W v - (W.deg v - 1 / 2)) +
                (B.h1 - 1 / 2) - B.s) * Sign.T W v)) := by
      apply Finset.sum_congr rfl
      intro v hv
      dsimp [psi]
      ring
    rw [hpt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hident, hsum_xY, hsum_degH, hsum_Y, hsum_high] at hsum_pos
  nlinarith [hγ, hφterm_p]

end DHK4.Cover
