
module

public import DHK4.Cover.HighEdge
public import DHK4.Cover.Edge

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace DHK4.Cover.Sign

open DenseHalfK4Free
open DHK4.Cover
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

noncomputable def high (v : Fin k) : ℝ :=
  if ¬ W.deg v < 1 / 2 then W.w v else 0

noncomputable def excess (v : Fin k) : ℝ := high W v * (W.deg v - 1 / 2)

noncomputable def T (v : Fin k) : ℝ := nb W.G (excess W) v

theorem high_zero (v : Fin k) (h : W.deg v < 1 / 2) : high W v = 0 := by
  unfold high
  have hn : ¬ (2⁻¹ ≤ W.deg v) := by linarith
  simp [hn]

theorem high_eq_weight (v : Fin k) (h : ¬ W.deg v < 1 / 2) : high W v = W.w v := by
  unfold high
  have hg : 2⁻¹ ≤ W.deg v := by linarith
  simp [hg]

theorem nb_high (v : Fin k) : nb W.G (high W) v = degH W v := by
  unfold nb degH high
  exact Finset.sum_congr rfl fun u _ => by
    by_cases h : W.G.Adj v u <;> simp [h]

theorem T_eq (v : Fin k) : T W v =
    ∑ u, if W.G.Adj v u ∧ ¬ W.deg u < 1 / 2 then
      W.w u * (W.deg u - 1 / 2) else 0 := by
  unfold T nb excess high
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : W.G.Adj v u
  · by_cases g : W.deg u < 1 / 2
    · simp [h, g]
    · simp [h, g]
  · simp [h]

theorem sum_T :
    ∑ v, high W v * T W v = ∑ v, excess W v * degH W v := by
  unfold T
  rw [pair_comm]
  simp_rw [nb_high]

theorem sum_T_eq :
    ∑ v, high W v * T W v =
      ∑ v, high W v * (W.deg v - 1 / 2) * degH W v := by
  rw [sum_T]
  apply Finset.sum_congr rfl
  intro v hv
  rfl

theorem sum_high : ∑ v, high W v = tVal W := by
  unfold high tVal WeightedK4Free.lam
  have hs := DHK4.Cover.hsplit W
  nlinarith [hs]

theorem sum_high_degH : ∑ v, high W v * degH W v = 2 * W.wMass := by
  unfold WeightedK4Free.wMass
  rw [WeightedK4Free.edgeMass_eq]
  have heq :
      (fun v : Fin k => W.w v * (if W.deg v < 1 / 2 then 0 else 1)) =
        high W := by
    funext v
    unfold high
    by_cases h : W.deg v < 1 / 2 <;> split_ifs <;> simp_all
  rw [heq]
  unfold ee
  simp_rw [nb_high]
  ring

theorem phi_term_nonneg (B : Bounds) (φ : ℝ → ℝ)
    (hB : InBounds W B)
    (hφ : ∀ a b : ℝ, 0 ≤ a + b → 0 ≤ φ a + φ b) :
    0 ≤ ∑ v, high W v * (W.deg v - 1 / 2) *
      φ (2 * (degH W v - (W.deg v - 1 / 2)) +
        (B.h1 - 1 / 2) - B.s) * T W v := by
  let q : Fin k → ℝ := fun v => high W v * (W.deg v - 1 / 2)
  let a : Fin k → ℝ := fun v =>
    q v * φ (2 * (degH W v - (W.deg v - 1 / 2)) +
      (B.h1 - 1 / 2) - B.s)
  have hq : ∀ v, 0 ≤ q v := by
    intro v
    change 0 ≤ high W v * (W.deg v - 1 / 2)
    by_cases hv : W.deg v < 1 / 2
    · rw [high_zero W v hv]
      simp
    · rw [high_eq_weight W v hv]
      exact mul_nonneg (W.w_nonneg v) (by linarith)
  have harg : ∀ v u, W.G.Adj v u → q v ≠ 0 → q u ≠ 0 →
      0 ≤ (2 * (degH W v - (W.deg v - 1 / 2)) +
        (B.h1 - 1 / 2) - B.s) +
        (2 * (degH W u - (W.deg u - 1 / 2)) +
        (B.h1 - 1 / 2) - B.s) := by
    intro v u hvu hqv hqu
    have hv : ¬ W.deg v < 1 / 2 := by
      by_contra h
      have hz : high W v = 0 := high_zero W v h
      have hzq : q v = 0 := by
        dsimp [q]
        rw [hz]
        ring
      exact hqv hzq
    have hu : ¬ W.deg u < 1 / 2 := by
      by_contra h
      have hz : high W u = 0 := high_zero W u h
      have hzq : q u = 0 := by
        dsimp [q]
        rw [hz]
        ring
      exact hqu hzq
    have hm := DHK4.Cover.high_edge_miss_ge W (aVal W + B.s) hB.tau_lo hv hu hvu
    have hmv : missM W v = aVal W + (degH W v - (W.deg v - 1 / 2)) := by
      unfold missM aVal
      have hd := DHK4.Cover.hdeg_split W v
      nlinarith
    have hmu : missM W u = aVal W + (degH W u - (W.deg u - 1 / 2)) := by
      unfold missM aVal
      have hd := DHK4.Cover.hdeg_split W u
      nlinarith
    rw [hmv, hmu] at hm
    have ha : aVal W ≤ B.h1 - 1 / 2 := by
      unfold aVal
      linarith [hB.h_hi]
    nlinarith [hm, ha]
  have hpair : ∀ v u,
      (if W.G.Adj v u then q v * q u *
        (φ (2 * (degH W v - (W.deg v - 1 / 2)) +
          (B.h1 - 1 / 2) - B.s) +
         φ (2 * (degH W u - (W.deg u - 1 / 2)) +
          (B.h1 - 1 / 2) - B.s)) else 0) ≥ 0 := by
    intro v u
    split_ifs with hvu
    · by_cases hqv : q v = 0
      · simp [hqv]
      by_cases hqu : q u = 0
      · simp [hqu]
      have hp := hφ _ _ (harg v u hvu hqv hqu)
      exact mul_nonneg (mul_nonneg (hq v) (hq u)) hp
    · exact le_rfl
  have hR : 0 ≤ ∑ v, ∑ u, if W.G.Adj v u then q v * q u *
        (φ (2 * (degH W v - (W.deg v - 1 / 2)) +
          (B.h1 - 1 / 2) - B.s) +
         φ (2 * (degH W u - (W.deg u - 1 / 2)) +
          (B.h1 - 1 / 2) - B.s)) else 0 := by
    exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => hpair v u
  have hcomm : (∑ v, a v * nb W.G q v) =
      ∑ v, q v * nb W.G a v := pair_comm W.G a q
  have hdouble :
      (∑ v, a v * nb W.G q v) + (∑ v, q v * nb W.G a v) =
        ∑ v, ∑ u, if W.G.Adj v u then q v * q u *
          (φ (2 * (degH W v - (W.deg v - 1 / 2)) +
            (B.h1 - 1 / 2) - B.s) +
           φ (2 * (degH W u - (W.deg u - 1 / 2)) +
            (B.h1 - 1 / 2) - B.s)) else 0 := by
    unfold a nb
    simp_rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hvu : W.G.Adj v u <;> simp [hvu]
    ring
  have hsum : 2 * (∑ v, a v * nb W.G q v) =
      ∑ v, ∑ u, if W.G.Adj v u then q v * q u *
        (φ (2 * (degH W v - (W.deg v - 1 / 2)) +
          (B.h1 - 1 / 2) - B.s) +
         φ (2 * (degH W u - (W.deg u - 1 / 2)) +
          (B.h1 - 1 / 2) - B.s)) else 0 := by
    calc
      2 * (∑ v, a v * nb W.G q v) =
          (∑ v, a v * nb W.G q v) + (∑ v, a v * nb W.G q v) := by ring
      _ = (∑ v, a v * nb W.G q v) + (∑ v, q v * nb W.G a v) :=
        congrArg (fun z => (∑ v, a v * nb W.G q v) + z) hcomm
      _ = _ := hdouble
  have hnon : 0 ≤ ∑ v, a v * nb W.G q v := by
    nlinarith [hR, hsum]
  have hqex : q = excess W := by
    funext v
    rfl
  rw [hqex] at hnon
  change 0 ≤ ∑ v, q v * φ (2 * (degH W v - (W.deg v - 1 / 2)) +
      (B.h1 - 1 / 2) - B.s) * T W v
  simpa [a, T] using hnon

end DHK4.Cover.Sign
