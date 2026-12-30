module

public import DHK4.Cover.Supply

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free

namespace Scaled
variable {k : ℕ} (W : WeightedK4Free k)

theorem F_pos : 0 < FVal := by norm_num [FVal, cExt]

theorem alternative (P : Fin k → ℝ) (hF : W.FailsStrict (cExt : ℝ))
    (hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u) (hb : ∑ u, P u ≤ 1 / 2) :
    4 * (cExt : ℝ) * (1 - ∑ u, P u) ^ 2 <
      W.density / 2 - (∑ u, P u * W.deg u) + ee W.G P ∨
    4 * (cExt : ℝ) * (1 - ∑ u, P u) ^ 2 <
      (1 - 2 * ∑ u, P u) ^ 2 * W.density / 2 +
      (1 - 2 * ∑ u, P u) * (∑ u, P u * W.deg u) + ee W.G P := by
  let b := ∑ u, P u
  let d := 2 * (1 - b)
  have hd : 0 < d := by unfold d b; linarith
  have hd1 : 1 ≤ d := by unfold d b; linarith
  let X := fun u => (W.w u - P u) / d
  have hX : ∀ u, 0 ≤ X u := fun u => div_nonneg (sub_nonneg.mpr (hP u).2) hd.le
  have hXw : ∀ u, X u ≤ W.w u := by
    intro u
    apply (div_le_iff₀ hd).mpr
    exact (sub_le_self _ (hP u).1).trans (le_mul_of_one_le_right (W.w_nonneg u) hd1)
  have hXm : ∑ u, X u = 1 / 2 := by
    unfold X
    rw [← Finset.sum_div, Finset.sum_sub_distrib, W.w_sum, div_eq_iff hd.ne']
    unfold d b
    ring
  obtain ⟨M, hM, hf⟩ := hF
  have halt := hM.trans_le (hf.profile hX hXw hXm)
  have hdeg : ee W.G W.w = W.density / 2 := by rw [W.density_eq]; ring
  rcases lt_max_iff.mp halt with h | h
  · left
    have hx := mul_lt_mul_of_pos_left h (sq_pos_of_pos hd)
    have he : (fun u => d * X u) = fun u => W.w u - P u := by
      funext u
      exact mul_div_cancel₀ _ hd.ne'
    rw [← ee_smul, he, ee_sub, hdeg] at hx
    change d ^ 2 * (cExt : ℝ) < W.density / 2 + ee W.G P - ∑ u, P u * W.deg u at hx
    unfold d b at hx
    linarith only [hx]
  · right
    have hx := mul_lt_mul_of_pos_left h (sq_pos_of_pos hd)
    have he : (fun u => d * (W.w u - X u)) =
        fun u => P u + (1 - 2 * b) * W.w u := by
      funext u
      rw [mul_sub, show d * X u = W.w u - P u from mul_div_cancel₀ _ hd.ne']
      unfold d
      ring
    have hp : (∑ u, P u * nb W.G (fun i => (1 - 2 * b) * W.w i) u) =
        (1 - 2 * b) * ∑ u, P u * W.deg u := by
      calc
        (∑ u, P u * nb W.G (fun i => (1 - 2 * b) * W.w i) u) =
            ∑ u, (1 - 2 * b) * (P u * W.deg u) := by
              apply Finset.sum_congr rfl
              intro u hu
              have hnb := nb_smul W.G (1 - 2 * b) W.w u
              rw [hnb, W.deg_eq]
              ring
        _ = (1 - 2 * b) * ∑ u, P u * W.deg u := by
              rw [← Finset.mul_sum]
    rw [← ee_smul, he, ee_add, ee_smul, hp, hdeg] at hx
    unfold d b at hx
    linarith only [hx]

theorem rearrange (P : Fin k → ℝ)
    (h : 4 * (cExt : ℝ) * (1 - ∑ u, P u) ^ 2 <
      W.density / 2 - (∑ u, P u * W.deg u) + ee W.G P) :
    ∑ u, P u * (W.deg u - 1 / 2) ≤ eps W / 2 - FVal * (1 - ∑ u, P u) ^ 2 -
      ((∑ u, P u) ^ 2 / 4 - ee W.G P) := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold eps FVal
  linarith only [h]

end Scaled

open Scaled

theorem scaled_half_of_second {k : ℕ} (W : WeightedK4Free k) (P : Fin k → ℝ)
    (hF : W.FailsStrict (cExt : ℝ)) (hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u) (hb : ∑ u, P u ≤ 1 / 2)
    (h2 : (1 - 2 * ∑ u, P u) ^ 2 * W.density / 2 + (1 - 2 * ∑ u, P u) * (∑ u, P u * W.deg u) + ee W.G P
      < 4 * (cExt : ℝ) * (1 - ∑ u, P u) ^ 2) :
    ∑ u, P u * (W.deg u - 1 / 2) ≤ eps W / 2 - FVal * (1 - ∑ u, P u) ^ 2 - ((∑ u, P u) ^ 2 / 4 - ee W.G P) := by
  let b := ∑ u, P u
  let d := 2 * (1 - b)
  have hd : 0 < d := by
    unfold d b
    linarith
  have hd1 : 1 ≤ d := by
    unfold d b
    linarith
  let X := fun u => (W.w u - P u) / d
  have hX : ∀ u, 0 ≤ X u := fun u =>
    div_nonneg (sub_nonneg.mpr (hP u).2) hd.le
  have hXw : ∀ u, X u ≤ W.w u := by
    intro u
    apply (div_le_iff₀ hd).mpr
    exact (sub_le_self _ (hP u).1).trans
      (le_mul_of_one_le_right (W.w_nonneg u) hd1)
  have hXm : ∑ u, X u = 1 / 2 := by
    unfold X
    rw [← Finset.sum_div, Finset.sum_sub_distrib, W.w_sum, div_eq_iff hd.ne']
    unfold d b
    ring
  obtain ⟨M, hM, hf⟩ := hF
  have hfail := hM.trans_le (hf.profile hX hXw hXm)
  have hbranch := lt_max_iff.mp hfail
  have hdeg : ee W.G W.w = W.density / 2 := by
    rw [W.density_eq]
    ring
  have hcomp : (fun u => d * (W.w u - X u)) =
      fun u => P u + (1 - 2 * b) * W.w u := by
    funext u
    rw [mul_sub, show d * X u = W.w u - P u from mul_div_cancel₀ _ hd.ne']
    unfold d
    ring
  have hp : (∑ u, P u * nb W.G (fun i => (1 - 2 * b) * W.w i) u) =
      (1 - 2 * b) * ∑ u, P u * W.deg u := by
    calc
      (∑ u, P u * nb W.G (fun i => (1 - 2 * b) * W.w i) u) =
          ∑ u, (1 - 2 * b) * (P u * W.deg u) := by
            apply Finset.sum_congr rfl
            intro u hu
            have hnb := nb_smul W.G (1 - 2 * b) W.w u
            rw [hnb, W.deg_eq]
            ring
      _ = (1 - 2 * b) * ∑ u, P u * W.deg u := by
            rw [← Finset.mul_sum]
  have hsecond : ¬ cExt < ee W.G (fun u => W.w u - X u) := by
    intro hs
    have hs' := mul_lt_mul_of_pos_left hs (sq_pos_of_pos hd)
    rw [← ee_smul, hcomp, ee_add, ee_smul, hp, hdeg] at hs'
    unfold d b at hs'
    nlinarith [hs', h2]
  have hfirst : cExt < ee W.G X := hbranch.resolve_right hsecond
  have hscaled := mul_lt_mul_of_pos_left hfirst (sq_pos_of_pos hd)
  have hsub : (fun u => d * X u) = fun u => W.w u - P u := by
    funext u
    exact mul_div_cancel₀ _ hd.ne'
  rw [← ee_smul, hsub, ee_sub, hdeg] at hscaled
  change d ^ 2 * (cExt : ℝ) < W.density / 2 + ee W.G P - ∑ u, P u * W.deg u at hscaled
  unfold d b at hscaled
  have hA : 4 * (cExt : ℝ) * (1 - ∑ u, P u) ^ 2 <
      W.density / 2 - (∑ u, P u * W.deg u) + ee W.G P := by
    linarith only [hscaled]
  exact rearrange W P hA

theorem scaled_half_first {k : ℕ} (W : WeightedK4Free k) (v : Fin k) (r : ℝ) (P : Fin k → ℝ)
    (hF : W.FailsStrict (cExt : ℝ)) (hv : 1 / 2 ≤ W.deg v) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hgap : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2)
    (hP : ∀ u, 0 ≤ P u ∧ P u ≤ W.w u) (hN : ∀ u, ¬ W.G.Adj v u → P u = 0)
    (hrb : r ≤ ∑ u, P u) (hb : ∑ u, P u ≤ 1 / 2) :
    ∑ u, P u * (W.deg u - 1 / 2) ≤ eps W / 2 - FVal * (1 - ∑ u, P u) ^ 2 -
      ((∑ u, P u) ^ 2 / 4 - ee W.G P) := by
  have hdegpos : 0 < W.deg v := by linarith
  let N : Fin k → ℝ := fun u => if W.G.Adj v u then W.w u else 0
  have hNmass : (∑ u, N u) = W.deg v := by
    simp [N, WeightedK4Free.deg]
  have hNnonneg : ∀ u, 0 ≤ N u := by
    intro u
    dsimp [N]
    split_ifs
    · exact W.w_nonneg u
    · norm_num
  have hNle : ∀ u, N u ≤ W.w u := by
    intro u
    dsimp [N]
    split_ifs
    · exact le_rfl
    · exact W.w_nonneg u
  have hNP : ∀ u, P u ≤ N u := by
    intro u
    by_cases ha : W.G.Adj v u
    · simpa [N, ha] using (hP u).2
    · rw [hN u ha]
      simp [N, ha]
  let q : ℝ := 1 / (2 * W.deg v)
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  let Q : Fin k → ℝ := fun u => q * N u
  have hQnonneg : ∀ u, 0 ≤ Q u := by
    intro u
    exact mul_nonneg hq0 (hNnonneg u)
  have hQle : ∀ u, Q u ≤ W.w u := by
    intro u
    have hqn : q * N u ≤ 1 * N u :=
      mul_le_mul_of_nonneg_right hq1 (hNnonneg u)
    dsimp [Q]
    calc
      q * N u ≤ 1 * N u := hqn
      _ = N u := by ring
      _ ≤ W.w u := hNle u
  have hQmass : (∑ u, Q u) = 1 / 2 := by
    dsimp [Q]
    rw [← Finset.mul_sum, hNmass]
    dsimp [q]
    field_simp
  have hQsupport : ∀ u, Q u ≠ 0 → W.G.Adj v u := by
    intro u hu
    by_contra ha
    have : Q u = 0 := by simp [Q, N, ha]
    exact hu this
  have hQee : ee W.G Q ≤ (1 : ℝ) / 16 := by
    have hm := mantel W.G hQnonneg (W.triFree_nbhd v hQsupport)
    rw [hQmass] at hm
    norm_num at hm ⊢
    exact hm
  let R : ℝ → Fin k → ℝ := fun s u => (1 - s) * P u + s * Q u
  let mass : ℝ → ℝ := fun s => ∑ u, R s u
  let dmass : ℝ → ℝ := fun s => ∑ u, R s u * W.deg u
  have hPmass0 : 0 ≤ ∑ u, P u := Finset.sum_nonneg fun u _ => (hP u).1
  have hRmass (s : ℝ) : mass s = (1 - s) * (∑ u, P u) + s * (1 / 2) := by
    dsimp [mass, R]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQmass]
  have hRdmass (s : ℝ) :
      dmass s = (1 - s) * (∑ u, P u * W.deg u) +
        s * (∑ u, Q u * W.deg u) := by
    dsimp [dmass, R]
    calc
      (∑ u, ((1 - s) * P u + s * Q u) * W.deg u) =
          ∑ u, ((1 - s) * (P u * W.deg u) + s * (Q u * W.deg u)) := by
            apply Finset.sum_congr rfl
            intro u hu
            ring
      _ = (1 - s) * (∑ u, P u * W.deg u) +
          s * (∑ u, Q u * W.deg u) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hRnonneg (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∀ u, 0 ≤ R s u := by
    intro u
    dsimp [R]
    exact add_nonneg
      (mul_nonneg (by linarith [hs.2]) (hP u).1)
      (mul_nonneg hs.1 (hQnonneg u))
  have hRle (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∀ u, R s u ≤ W.w u := by
    intro u
    have h1 : (1 - s) * P u ≤ (1 - s) * W.w u :=
      mul_le_mul_of_nonneg_left (hP u).2 (by linarith [hs.2])
    have h2 : s * Q u ≤ s * W.w u :=
      mul_le_mul_of_nonneg_left (hQle u) hs.1
    dsimp [R]
    calc
      (1 - s) * P u + s * Q u ≤ (1 - s) * W.w u + s * W.w u :=
        add_le_add h1 h2
      _ = W.w u := by ring
  have hRsupport (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∀ u, R s u ≠ 0 → W.G.Adj v u := by
    intro u hu
    by_contra ha
    have hP0 : P u = 0 := hN u ha
    have hQ0 : Q u = 0 := by simp [Q, N, ha]
    have : R s u = 0 := by simp [R, hP0, hQ0]
    exact hu this
  have hRmass_le (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : mass s ≤ 1 / 2 := by
    rw [hRmass]
    have hb' : 0 ≤ (1 / 2 : ℝ) - ∑ u, P u := by linarith [hb]
    have hmul := mul_le_mul_of_nonneg_right hs.2 hb'
    nlinarith [hmul]
  have hRmass_ge (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : r ≤ mass s := by
    rw [hRmass]
    have h1 : 0 ≤ (1 - s) * ((∑ u, P u) - r) :=
      mul_nonneg (by linarith [hs.2]) (by linarith [hrb])
    have h2' : 0 ≤ s * ((1 : ℝ) / 2 - r) :=
      mul_nonneg hs.1 (by linarith [hr2])
    nlinarith [h1, h2']
  let A : ℝ → ℝ := fun s => W.density / 2 - dmass s + ee W.G (R s)
  let B : ℝ → ℝ := fun s =>
    (1 - 2 * mass s) ^ 2 * W.density / 2 + (1 - 2 * mass s) * dmass s +
      ee W.G (R s)
  let T : ℝ → ℝ := fun s => 4 * (cExt : ℝ) * (1 - mass s) ^ 2
  let L : ℝ → ℝ := fun s => W.density * mass s - dmass s
  have hdens : W.density = eps W + 1 / 2 := by
    unfold eps
    ring
  have heps : 2 * FVal < eps W := by
    obtain ⟨M, hM, hf⟩ := hF
    let H : Fin k → ℝ := fun u => W.w u / 2
    have hH0 : ∀ u, 0 ≤ H u := by
      intro u
      dsimp [H]
      nlinarith [W.w_nonneg u]
    have hH1 : ∀ u, H u ≤ W.w u := by
      intro u
      dsimp [H]
      linarith [W.w_nonneg u]
    have hHm : ∑ u, H u = 1 / 2 := by
      dsimp [H]
      calc
        (∑ u, W.w u / 2) = ∑ u, (1 / 2 : ℝ) * W.w u := by
          apply Finset.sum_congr rfl
          intro u hu
          ring
        _ = (1 / 2 : ℝ) * ∑ u, W.w u := by rw [Finset.mul_sum]
        _ = 1 / 2 := by rw [W.w_sum]; norm_num
    have hh := hM.trans_le (hf.profile hH0 hH1 hHm)
    have hhe : ee W.G H = W.density / 8 := by
      have heq : H = fun u => (1 / 2) * W.w u := by
        funext u
        dsimp [H]
        ring
      rw [heq, ee_smul, W.density_eq]
      ring
    have hhc : ee W.G (fun u => W.w u - H u) = W.density / 8 := by
      have heq : (fun u => W.w u - H u) = H := by
        funext u
        dsimp [H]
        ring
      rw [heq, hhe]
    rw [hhe, hhc] at hh
    norm_num at hh
    unfold FVal
    unfold eps
    nlinarith
  have hpoly (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      0 < FVal * (mass s) ^ 2 + 2 * (eps W / 2 - FVal) * mass s -
        (eps W / 2 - FVal) := by
    have hΔ : 0 < eps W / 2 - FVal := by linarith
    have hpoly_r : 0 < FVal * r ^ 2 + 2 * (eps W / 2 - FVal) * r -
        (eps W / 2 - FVal) := by
      linarith [hgap]
    have hmr : r ≤ mass s := hRmass_ge s hs
    have hprod : 0 ≤ (mass s - r) *
        (FVal * (mass s + r) + 2 * (eps W / 2 - FVal)) := by
      apply mul_nonneg
      · linarith
      · have hmr0 : 0 ≤ mass s := by
          exact Finset.sum_nonneg (fun u _ => hRnonneg s hs u)
        nlinarith [F_pos, hΔ, hmr, hmr0, hr]
    nlinarith [hpoly_r, hprod]
  have hneq (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : A s ≠ B s := by
    intro heq
    have halt := alternative W (R s) hF
      (fun u => ⟨hRnonneg s hs u, hRle s hs u⟩) (hRmass_le s hs)
    have hm := mantel W.G (hRnonneg s hs) (W.triFree_nbhd v (hRsupport s hs))
    have hm' : ee W.G (R s) ≤ (mass s) ^ 2 / 4 := by
      simpa [mass] using hm
    have hident : T s - A s =
        FVal * (mass s) ^ 2 + 2 * (eps W / 2 - FVal) * mass s -
          (eps W / 2 - FVal) + (mass s) ^ 2 / 4 - ee W.G (R s) := by
      calc
        T s - A s = T s - B s := by rw [heq]
        _ = FVal * (mass s) ^ 2 + 2 * (eps W / 2 - FVal) * mass s -
            (eps W / 2 - FVal) + (mass s) ^ 2 / 4 - ee W.G (R s) := by
              dsimp [T, B]
              rw [hdens]
              unfold FVal
              have heqfactor :
                  2 * (1 - mass s) * (W.density * mass s - dmass s) = 0 := by
                have hc : A s - B s =
                    2 * (1 - mass s) * (W.density * mass s - dmass s) := by
                  dsimp [A, B]
                  ring
                rw [← hc]
                linarith
              have hfacpos : 0 < 2 * (1 - mass s) := by
                nlinarith [hRmass_le s hs]
              have hmb : W.density * mass s - dmass s = 0 := by
                rcases mul_eq_zero.mp heqfactor with hzero | hzero
                · exact False.elim ((ne_of_gt hfacpos) hzero)
                · exact hzero
              have hmb' : (eps W + 1 / 2) * mass s - dmass s = 0 := by
                simpa [hdens] using hmb
              linear_combination (1 - 2 * mass s) * hmb'
    have halt' : T s < A s ∨ T s < B s := by
      exact halt
    have hlt : A s < T s := by
      nlinarith [hident, hpoly s hs, hm']
    rcases halt' with halt | halt
    · exact (not_lt_of_ge (le_of_lt halt)) hlt
    · have halt' : T s < A s := by
        calc
          T s < B s := halt
          _ = A s := heq.symm
      exact (not_lt_of_ge (le_of_lt halt')) hlt
  have hmass1 : mass 1 = 1 / 2 := by
    rw [hRmass]
    ring
  have hR1 : R 1 = Q := by
    funext u
    dsimp [R]
    ring
  have hB1T1 : B 1 < T 1 := by
    calc
      B 1 = ee W.G Q := by
        dsimp [B]
        rw [hmass1, hR1]
        ring
      _ ≤ (1 : ℝ) / 16 := hQee
      _ < 4 * (cExt : ℝ) * (1 - (1 / 2 : ℝ)) ^ 2 := by
        norm_num [cExt]
      _ = T 1 := by
        dsimp [T]
        rw [hmass1]
  have hA1 : T 1 < A 1 := by
    have halt := alternative W (R 1) hF
      (fun u => ⟨hRnonneg 1 ⟨by norm_num, by norm_num⟩ u,
        hRle 1 ⟨by norm_num, by norm_num⟩ u⟩)
      (hRmass_le 1 ⟨by norm_num, by norm_num⟩)
    change T 1 < A 1 ∨ T 1 < B 1 at halt
    rcases halt with halt | halt
    · exact halt
    · exact False.elim (lt_asymm hB1T1 halt)
  have hA1B1 : B 1 < A 1 := lt_trans hB1T1 hA1
  have hcostL (s : ℝ) :
      A s - B s = 2 * (1 - mass s) * L s := by
    dsimp [A, B, L]
    ring
  have hL1 : 0 < L 1 := by
    have hfac : 0 < 2 * (1 - mass 1) := by
      rw [hmass1]
      norm_num
    nlinarith [hcostL 1, hA1B1]
  have hLaff (s : ℝ) : L s = (1 - s) * L 0 + s * L 1 := by
    dsimp [L]
    rw [hRmass s, hRdmass s, hRmass 0, hRdmass 0, hRmass 1, hRdmass 1]
    ring
  have hL0 : 0 < L 0 := by
    by_contra hn
    have hL0le : L 0 ≤ 0 := le_of_not_gt hn
    have hden : 0 < L 1 - L 0 := by linarith
    let s0 : ℝ := -L 0 / (L 1 - L 0)
    have hs0 : s0 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · dsimp [s0]
        exact div_nonneg (by linarith) (le_of_lt hden)
      · dsimp [s0]
        apply (div_le_iff₀ hden).mpr
        linarith [hL1]
    have hroot : L s0 = 0 := by
      rw [hLaff]
      dsimp [s0]
      field_simp [ne_of_gt hden]
      ring
    have heq : A s0 = B s0 := by
      have hc := hcostL s0
      rw [hroot] at hc
      nlinarith only [hc]
    exact (hneq s0 hs0) heq
  have hB0A0 : B 0 < A 0 := by
    have hfac : 0 < 2 * (1 - mass 0) := by
      have hm0 := hRmass_le 0 ⟨by norm_num, by norm_num⟩
      nlinarith
    nlinarith [hcostL 0, hL0]
  have hTA0 : T 0 < A 0 := by
    have halt := alternative W (R 0) hF
      (fun u => ⟨hRnonneg 0 ⟨by norm_num, by norm_num⟩ u,
        hRle 0 ⟨by norm_num, by norm_num⟩ u⟩)
      (hRmass_le 0 ⟨by norm_num, by norm_num⟩)
    rcases halt with halt | halt
    · exact halt
    · exact lt_trans halt hB0A0
  have hmass0 : mass 0 = ∑ u, P u := by
    rw [hRmass]
    ring
  have hdmass0 : dmass 0 = ∑ u, P u * W.deg u := by
    dsimp [dmass]
    rw [show R 0 = P by funext u; dsimp [R]; ring]
  have hA0 : 4 * (cExt : ℝ) * (1 - ∑ u, P u) ^ 2 <
      W.density / 2 - (∑ u, P u * W.deg u) + ee W.G P := by
    calc
      4 * (cExt : ℝ) * (1 - ∑ u, P u) ^ 2 = T 0 := by
        dsimp [T]
        rw [hmass0]
      _ < A 0 := hTA0
      _ = W.density / 2 - (∑ u, P u * W.deg u) + ee W.G P := by
        dsimp [A]
        rw [hdmass0]
        rw [show R 0 = P by funext u; dsimp [R]; ring]
  exact rearrange W P hA0

end DHK4.Cover
