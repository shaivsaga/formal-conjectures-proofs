module

public import H0Region.Avg

/-! # Lemma R: spectral bound for the ring graph, by elementary squares -/

@[expose] public section

namespace DenseHalfK4Free
namespace H0R

section Vector
variable {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]

theorem hs_sq {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (f : Fin k → ℝ) (α β : ℝ) :
    0 ≤ 2 * ee G x - 2 * α * (2 * ee G x) + 2 * β * cr G (fun v => x v * f v) (fun v => x v * f v)
      + α ^ 2 * (∑ v, x v) ^ 2 - 2 * α * β * (∑ v, x v * f v) ^ 2 + β ^ 2 * (∑ v, x v * f v ^ 2) ^ 2 := by
  have h0 : 0 ≤ ∑ u, ∑ v, x u * x v * ((if G.Adj u v then 1 else 0) - α + β * (f u * f v)) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (hx u) (hx v)) (sq_nonneg _)
  refine h0.trans_eq ?_
  have e1 : 2 * ee G x = ∑ u, ∑ v, x u * x v * (if G.Adj u v then 1 else 0) := by
    unfold ee nb; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have e2 : cr G (fun v => x v * f v) (fun v => x v * f v)
      = ∑ u, ∑ v, x u * x v * ((if G.Adj u v then 1 else 0) * (f u * f v)) := by
    unfold cr nb; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have e3 : (∑ v, x v) ^ 2 = ∑ u, ∑ v, x u * x v := by rw [sq, Finset.sum_mul_sum]
  have e4 : (∑ v, x v * f v) ^ 2 = ∑ u, ∑ v, x u * x v * (f u * f v) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have e5 : (∑ v, x v * f v ^ 2) ^ 2 = ∑ u, ∑ v, x u * x v * (f u ^ 2 * f v ^ 2) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [e1, e2, e3, e4, e5]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- `⟨f, A f⟩ ≥ -g |f|²` whenever `g² ≥ a t - a²`, `a = 2e/t`. -/
theorem spec {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) {t a g : ℝ} (ht : ∑ v, x v = t) (ht0 : 0 < t)
    (ha0 : 0 ≤ a) (ha : a * t = 2 * ee G x) (hg : 0 < g) (hg2 : a * t - a ^ 2 ≤ g ^ 2) (f : Fin k → ℝ) :
    0 ≤ cr G (fun v => x v * f v) (fun v => x v * f v) + g * ∑ v, x v * f v ^ 2 := by
  set N := ∑ v, x v * f v ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun v _ => mul_nonneg (hx v) (sq_nonneg _)
  rcases hN0.eq_or_lt with h | hpos
  · have hz : ∀ v, x v * f v = 0 := by
      intro v
      have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (hx v) (sq_nonneg (f v))).mp h.symm v
        (Finset.mem_univ v)
      rcases mul_eq_zero.mp this with h1 | h1
      · simp [h1]
      · simp [pow_eq_zero_iff (two_ne_zero)] at h1; simp [h1]
    simp [cr, hz, ← h]
  have h1 := hs_sq G hx f (a / t) (g / N)
  rw [← ha, ht, ← hN] at h1
  set B := cr G (fun v => x v * f v) (fun v => x v * f v)
  have h2 : 0 ≤ 2 * (a / t) * (g / N) * (∑ v, x v * f v) ^ 2 := by positivity
  have h3 : a * t - 2 * (a / t) * (a * t) + (a / t) ^ 2 * t ^ 2 = a * t - a ^ 2 := by field_simp; ring
  have h4 : (g / N) ^ 2 * N ^ 2 = g ^ 2 := by field_simp
  have h5 : 0 ≤ 2 * (g / N) * (B + g * N) := by
    have e : 2 * (g / N) * (B + g * N) = 2 * (g / N) * B + 2 * g ^ 2 := by field_simp
    rw [e]; linarith
  exact nonneg_of_mul_nonneg_right h5 (by positivity)

/-- **Lemma R.** Lower bound for `⟨d, A d⟩` against a small nonnegative weight `r`. -/
theorem lemmaR {x r : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hr : ∀ u, 0 ≤ r u) {t a κ s : ℝ} (ht : ∑ v, x v = t)
    (ht0 : 0 < t) (ha0 : 0 ≤ a) (ha : a * t = 2 * ee G x) (hκ : 0 < κ) (hg : 0 < 2 * a - κ)
    (hg2 : a * t - a ^ 2 ≤ (2 * a - κ) ^ 2) :
    a ^ 3 * t + 4 * a * s * (∑ v, x v * nb G x v * r v) - 2 * a * s ^ 2 * (∑ v, x v * r v ^ 2)
        - 4 * a ^ 2 * s * (∑ v, x v * r v)
        - s ^ 2 / κ * ((∑ v, x v * r v) * ∑ v, x v * nb G x v * r v) ≤ P4 G x := by
  let d := nb G x
  let Ar := nb G (fun v => x v * r v)
  let η : Fin k → ℝ := fun v => d v - a - s * r v
  have hsp := spec G hx ht ht0 ha0 ha hg hg2 η
  have hdsum : ∑ v, x v * d v = a * t := by simp only [d]; rw [ha]; unfold ee; ring
  -- expansions
  have eAη : ∀ v, nb G (fun v => x v * η v) v = nb G (fun v => x v * d v) v - a * d v - s * Ar v := by
    intro v
    have e : (fun v => x v * η v) = fun v => (x v * d v - a * x v) - s * (x v * r v) := by
      funext u; simp only [η]; ring
    rw [e, nb_sub, nb_sub, nb_smul, nb_smul]
  have c1 : ∑ v, x v * nb G (fun v => x v * d v) v = ∑ v, x v * d v * d v := by
    have := pair_comm G x (fun v => x v * d v)
    rw [this]
  have c2 : ∑ v, x v * r v * nb G (fun v => x v * d v) v = ∑ v, x v * d v * Ar v :=
    pair_comm G (fun v => x v * r v) (fun v => x v * d v)
  have c3 : ∑ v, x v * Ar v = ∑ v, x v * d v * r v := by
    have := pair_comm G x (fun v => x v * r v)
    rw [this]; exact Finset.sum_congr rfl fun v _ => by simp only [d]; ring
  -- the square that absorbs the cross term
  have hsq : ∀ v, 0 ≤ x v * (κ * η v ^ 2 + 2 * s * Ar v * η v + s ^ 2 / κ * Ar v ^ 2) := by
    intro v
    refine mul_nonneg (hx v) ?_
    have e : κ * η v ^ 2 + 2 * s * Ar v * η v + s ^ 2 / κ * Ar v ^ 2 = (κ * η v + s * Ar v) ^ 2 / κ := by
      field_simp; ring
    rw [e]; positivity
  have hsqs := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hsq v
  have hAr0 : ∀ v, 0 ≤ Ar v := fun v => nb_nonneg G (fun u => mul_nonneg (hx u) (hr u)) v
  have hArle : ∀ v, Ar v ≤ ∑ v, x v * r v := fun v => nb_le_mass G (fun u => mul_nonneg (hx u) (hr u)) v
  have hAr2 : ∑ v, x v * Ar v ^ 2 ≤ (∑ v, x v * r v) * ∑ v, x v * d v * r v := by
    rw [← c3, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hArle v) (hAr0 v)) (hx v)
    linarith
  have hrr : 0 ≤ ∑ v, x v * r v * Ar v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hx v) (hr v)) (hAr0 v)
  -- turn everything into the scalar sums
  have t1 : cr G (fun v => x v * η v) (fun v => x v * η v)
      = P4 G x - a * (∑ v, x v * d v * d v) - s * (∑ v, x v * d v * Ar v)
        - a * ((∑ v, x v * d v * d v) - a * (a * t) - s * ∑ v, x v * d v * r v)
        - s * ((∑ v, x v * d v * Ar v) - a * (∑ v, x v * d v * r v) - s * ∑ v, x v * r v * Ar v) := by
    unfold cr
    simp only [eAη]
    rw [← hdsum]; nth_rw 2 [← c1]; rw [← c2]; nth_rw 2 [← c3]; nth_rw 1 [c2]
    unfold P4
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp only [η, d]; ring
  have t2 : ∑ v, x v * η v ^ 2 = (∑ v, x v * d v * d v) - 2 * a * (a * t) + a ^ 2 * t
      - 2 * s * (∑ v, x v * d v * r v) + 2 * a * s * (∑ v, x v * r v) + s ^ 2 * ∑ v, x v * r v ^ 2 := by
    rw [← hdsum, ← ht]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp only [η]; ring
  have t3 : ∑ v, x v * (κ * η v ^ 2 + 2 * s * Ar v * η v + s ^ 2 / κ * Ar v ^ 2)
      = κ * (∑ v, x v * η v ^ 2) + 2 * s * ((∑ v, x v * d v * Ar v) - a * (∑ v, x v * d v * r v)
        - s * ∑ v, x v * r v * Ar v) + s ^ 2 / κ * ∑ v, x v * Ar v ^ 2 := by
    rw [← c3]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp only [η]; ring
  rw [t3] at hsqs
  have hκs : s ^ 2 / κ * ∑ v, x v * Ar v ^ 2
      ≤ s ^ 2 / κ * ((∑ v, x v * r v) * ∑ v, x v * d v * r v) :=
    mul_le_mul_of_nonneg_left hAr2 (by positivity)
  rw [t1] at hsp
  have hs2 := mul_nonneg (sq_nonneg s) hrr
  change a ^ 3 * t + 4 * a * s * (∑ v, x v * d v * r v) - 2 * a * s ^ 2 * (∑ v, x v * r v ^ 2)
        - 4 * a ^ 2 * s * (∑ v, x v * r v)
        - s ^ 2 / κ * ((∑ v, x v * r v) * ∑ v, x v * d v * r v) ≤ P4 G x
  have e2 : (2 * a - κ) * (∑ v, x v * η v ^ 2) = 2 * a * (∑ v, x v * η v ^ 2) - κ * ∑ v, x v * η v ^ 2 := by ring
  rw [e2] at hsp
  have e3 : 2 * a * (∑ v, x v * η v ^ 2) = 2 * a * ((∑ v, x v * d v * d v) - 2 * a * (a * t) + a ^ 2 * t
      - 2 * s * (∑ v, x v * d v * r v) + 2 * a * s * (∑ v, x v * r v) + s ^ 2 * ∑ v, x v * r v ^ 2) := by rw [t2]
  rw [e3] at hsp
  linarith

end Vector
end H0R
end DenseHalfK4Free
