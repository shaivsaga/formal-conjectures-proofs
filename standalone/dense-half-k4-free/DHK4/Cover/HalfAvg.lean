module

public import DHK4.Cover.Supply

@[expose] public section

namespace DHK4.Cover

open DenseHalfK4Free

theorem half_avg_pivot {k : ℕ} (W : WeightedK4Free k) (x : Fin k → ℝ)
    (hx : ∀ u, 0 ≤ x u) (j : ℝ) (hm : ∑ u, x u = j) (v : Fin k) :
    ee W.G x ≤ j ^ 2 / 4 + j / 2 * (j - nb W.G x v) := by
  let a : Fin k → ℝ := fun u => if W.G.Adj v u then x u else 0
  let b : Fin k → ℝ := fun u => x u - a u
  have ha : ∀ u, 0 ≤ a u := by
    intro u
    dsimp [a]
    split <;> simp [hx u]
  have hb : ∀ u, 0 ≤ b u := by
    intro u
    dsimp [b, a]
    split <;> simp [hx u]
  have ht := W.triFree_nbhd v (x := a) (by
    intro u hu
    by_contra hn
    exact hu (ite_eq_right hn))
  have hea := mantel W.G ha ht
  have heb : ee W.G b ≤ (∑ u, b u) ^ 2 / 2 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      mul_le_mul_of_nonneg_left (nb_le_mass W.G hb u) (hb u)
    rw [← Finset.sum_mul] at h
    unfold ee
    linarith only [h]
  have hab : (∑ u, b u * nb W.G a u) ≤ (∑ u, b u) * ∑ u, a u := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (nb_le_mass W.G ha u) (hb u)
  have hsum : ∑ u, b u = j - nb W.G x v := by
    unfold b a
    rw [Finset.sum_sub_distrib, hm]
    simp [nb]
  have hsum_a : (∑ u, a u) = nb W.G x v := by
    unfold a nb
    apply Finset.sum_congr rfl
    intro u hu
    by_cases h : W.G.Adj v u <;> simp [h]
  have he := ee_add W.G b a
  rw [show (fun u => b u + a u) = x from funext fun u => sub_add_cancel _ _] at he
  rw [hsum] at heb hab
  have hda : ∑ u, a u = nb W.G x v := hsum_a
  change ee W.G a ≤ (nb W.G x v) ^ 2 / 4 at hea
  change _ ≤ (j - nb W.G x v) * nb W.G x v at hab
  linarith only [he, hea, heb, hab, sq_nonneg (j - nb W.G x v)]

end DHK4.Cover

namespace DHK4.Cover
open DenseHalfK4Free

theorem high_half_avg_gen : HighHalfAvgGenSpec := by
  intro k W x y j hx hxl hy hyv hxsum hysum hj
  let f : Fin k → ℝ := fun v => j - nb W.G x v
  have hf : ∀ v, 0 ≤ f v := by
    intro v
    dsimp [f]
    have hn := nb_le_mass W.G (fun u => (hx u).1) v
    nlinarith [hxsum]
  have hm : 0 < (1 / 2 - j) := by linarith
  have hmul := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    mul_le_mul_of_nonneg_left (half_avg_pivot W x (fun u => (hx u).1) j hxsum v)
      ((hy v).1))
  rw [← Finset.sum_mul] at hmul
  rw [hysum] at hmul
  have hexpand : (∑ v, y v * (j ^ 2 / 4 + j / 2 * (j - nb W.G x v))) =
      (j ^ 2 / 4) * (∑ v, y v) + j / 2 *
        (∑ v, y v * (j - nb W.G x v)) := by
    calc
      _ = ∑ v, ((j ^ 2 / 4) * y v + (j / 2) * (y v * (j - nb W.G x v))) := by
        apply Finset.sum_congr rfl
        intro v hv
        ring
      _ = (∑ v, (j ^ 2 / 4) * y v) + ∑ v, (j / 2) * (y v * (j - nb W.G x v)) := by
        rw [Finset.sum_add_distrib]
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand, hysum] at hmul
  have hxp : ee W.G x ≤ j ^ 2 / 4 + j / (2 * (1 / 2 - j)) *
      (∑ v, y v * (j - nb W.G x v)) := by
    have hn : (1 - j * 2 : ℝ) ≠ 0 := by nlinarith
    have heq : j ^ 2 / 4 + j / (2 * (1 / 2 - j)) *
        (∑ v, y v * (j - nb W.G x v)) =
        (j ^ 2 / 4 * (1 / 2 - j) + j / 2 *
          (∑ v, y v * (j - nb W.G x v))) / (1 / 2 - j) := by
      field_simp [ne_of_gt hm, hn]
    rw [heq]
    apply (le_div_iff₀ hm).2
    nlinarith [hmul]
  have hcross : (∑ v, y v * nb W.G x v) =
      j * (1 / 2 - j) - ∑ v, y v * f v := by
    calc
      _ = ∑ v, (j * y v - y v * (j - nb W.G x v)) := by
        apply Finset.sum_congr rfl
        intro v hv
        ring
      _ = j * (∑ v, y v) - ∑ v, y v * (j - nb W.G x v) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hysum]
  have hs : 0 ≤ ∑ v, y v * f v := Finset.sum_nonneg fun v _ => mul_nonneg (hy v).1 (hf v)
  have hc : 0 ≤ 1 - j / (2 * (1 / 2 - j)) := by
    apply sub_nonneg.mpr
    have hd : 0 < 2 * (1 / 2 - j) := by linarith
    rw [div_le_iff₀ hd]
    linarith
  calc
    ee W.G (fun v => x v + y v) = ee W.G x + ee W.G y + ∑ v, x v * nb W.G y v := ee_add W.G x y
    _ = ee W.G x + ee W.G y + ∑ v, y v * nb W.G x v := by rw [pair_comm]
    _ ≤ (j ^ 2 / 4 + j / (2 * (1 / 2 - j)) * (∑ v, y v * f v)) + ee W.G y +
        (j * (1 / 2 - j) - ∑ v, y v * f v) := by nlinarith [hxp, hcross]
    _ ≤ j / 2 - 3 * j ^ 2 / 4 + ee W.G y := by nlinarith

end DHK4.Cover
