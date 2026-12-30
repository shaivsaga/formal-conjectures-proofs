module

public import DHK4.Shoulder.CoverFloor

/-! # The price test, UPPER_PROOF section 3 -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free DHK4.Cover.Parts DHK4.Shoulder
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

/-- On a low triangle the `δ` values sum to at least `t`. -/
theorem delta_triple {a b c : Fin k} (hab : W.G.Adj a b) (hac : W.G.Adj a c) (hbc : W.G.Adj b c) :
    tVal W ≤ missDelta W a + missDelta W b + missDelta W c := by
  unfold missDelta
  rw [← hi_nb, ← hi_nb, ← hi_nb, ← hi_sum]
  unfold nb
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have := hi_nn W z
  by_cases h1 : W.G.Adj a z <;> by_cases h2 : W.G.Adj b z <;> by_cases h3 : W.G.Adj c z
  · exact (W.no_k4 hab hac h1 hbc h2 h3).elim
  all_goals simp [h1, h2, h3, this]

theorem price_test : PriceTestSpec := by
  intro k W B r s hF hI hr hk hτ hUc h3 hδ
  have hl := hI.h_lo; have hh1 := hI.h_hi; have hlh := hI.h_half; have h1 := hI.h_lt_one
  have hl2 : 1 / 2 < W.lam := by linarith
  have ha : 0 < aVal W := sub_pos.mpr hl2
  have hal : aVal W < W.lam := by unfold aVal; linarith
  -- `{δ ≥ r/2}` is a low cover
  let S : Finset (Fin k) := Finset.univ.filter fun v => W.deg v < 1 / 2 ∧ r / 2 ≤ missDelta W v
  have hS : IsLowCover W S := by
    refine ⟨fun v hv => (Finset.mem_filter.mp hv).2.1, fun u v huv hu hv => ?_⟩
    have h := hδ u v huv hu hv
    rcases le_or_gt (r / 2) (missDelta W u) with g | g
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, g⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, by linarith⟩)
  have hw := hτ S hS
  set q := onS W S with hq
  have q0 := onS_nn W S
  have q1 := onS_le W S
  have qm : ∑ v, q v = coverWeight W S := onS_mass W hS
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = coverWeight W S := ⟨_, rfl⟩
  rw [← hσ] at hw qm
  have hσ0 : 0 < σ := by unfold aVal at hw; linarith
  -- a low profile of mass `a` with as much of the cover as possible
  obtain ⟨P, P0, P1, Pm, Pq⟩ : ∃ P : Fin k → ℝ, (∀ v, 0 ≤ P v) ∧ (∀ v, P v ≤ lo W v) ∧
      ∑ v, P v = aVal W ∧ min (aVal W) σ ≤ ∑ v, if r / 2 ≤ missDelta W v then P v else 0 := by
    have hin : ∀ v, r / 2 ≤ missDelta W v ∨ q v = 0 := fun v => by
      by_cases h : r / 2 ≤ missDelta W v
      · exact Or.inl h
      · right; rw [hq]; unfold onS
        exact ite_eq_right fun hv => h (Finset.mem_filter.mp hv).2.2
    rcases le_total (aVal W) σ with h | h
    · refine ⟨fun v => aVal W / σ * q v, fun v => mul_nonneg (div_nonneg ha.le hσ0.le) (q0 v),
        fun v => (mul_le_of_le_one_left (q0 v) ((div_le_one hσ0).mpr h)).trans (q1 v),
        by rw [← Finset.mul_sum, qm]; exact div_mul_cancel₀ _ hσ0.ne', ?_⟩
      rw [min_eq_left h]
      refine le_of_eq ?_
      have : ∑ v, (if r / 2 ≤ missDelta W v then aVal W / σ * q v else 0) = ∑ v, aVal W / σ * q v :=
        Finset.sum_congr rfl fun v _ => by
          rcases hin v with g | g
          · exact ite_eq_left g
          · rw [g, mul_zero, ite_self]
      rw [this, ← Finset.mul_sum, qm]; exact (div_mul_cancel₀ _ hσ0.ne').symm
    · have hd : 0 < W.lam - σ := by linarith
      have hr0 : ∀ v, 0 ≤ lo W v - q v := fun v => sub_nonneg.mpr (q1 v)
      obtain ⟨y, hy⟩ : ∃ y, y = (aVal W - σ) / (W.lam - σ) := ⟨_, rfl⟩
      have hy0 : 0 ≤ y := hy ▸ div_nonneg (by linarith) hd.le
      have hy1 : y ≤ 1 := hy ▸ (div_le_one hd).mpr (by linarith)
      have hyd : y * (W.lam - σ) = aVal W - σ := hy ▸ div_mul_cancel₀ _ hd.ne'
      refine ⟨fun v => q v + y * (lo W v - q v), fun v => add_nonneg (q0 v) (mul_nonneg hy0 (hr0 v)),
        fun v => by linarith [mul_le_of_le_one_left (hr0 v) hy1],
        by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, qm, lo_sum, hyd]; ring, ?_⟩
      rw [min_eq_right h, ← qm]
      refine Finset.sum_le_sum fun v _ => ?_
      have g1 := mul_nonneg hy0 (hr0 v)
      change q v ≤ if r / 2 ≤ missDelta W v then q v + y * (lo W v - q v) else 0
      rcases hin v with g | g
      · rw [ite_eq_left g]; linarith
      · split_ifs
        · linarith
        · exact g.le
  have ht3 : r / 2 ≤ tVal W / 3 := by unfold tVal; linarith
  -- the part with `δ ≥ t/3`
  let P2 : Fin k → ℝ := fun v => if tVal W / 3 ≤ missDelta W v then P v else 0
  let P3 : Fin k → ℝ := fun v => if tVal W / 3 ≤ missDelta W v then 0 else P v
  have P20 : ∀ v, 0 ≤ P2 v := fun v => by simp only [P2]; split_ifs; exacts [P0 v, le_rfl]
  have P30 : ∀ v, 0 ≤ P3 v := fun v => by simp only [P3]; split_ifs; exacts [le_rfl, P0 v]
  have P23 : ∀ v, P3 v + P2 v = P v := fun v => by simp only [P2, P3]; split_ifs <;> ring
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ v, P2 v := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ Finset.sum_nonneg fun v _ => P20 v
  have m3 : ∑ v, P3 v = aVal W - b := by
    have : ∑ v, P3 v + ∑ v, P2 v = aVal W := by
      rw [← Finset.sum_add_distrib, ← Pm]; exact Finset.sum_congr rfl fun v _ => P23 v
    linarith
  have eP : ee W.G P ≤ aVal W ^ 2 / 4 + aVal W * b / 2 := by
    have h4 : ee W.G P3 ≤ (∑ v, P3 v) ^ 2 / 4 := mantel W.G P30 fun u v z hu hv hz h1 h2 h3 => by
      have g : ∀ v, P3 v ≠ 0 → missDelta W v < tVal W / 3 := fun v hv => by
        by_contra hn; exact hv (ite_eq_left (not_lt.mp hn))
      linarith [delta_triple W h1 h2 h3, g u hu, g v hv, g z hz]
    have h5 : ee W.G P2 ≤ b ^ 2 / 2 := by
      have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (nb_le_mass W.G P20 v) (P20 v)
      rw [← Finset.sum_mul, ← hb] at this
      unfold ee; linarith
    have h6 : ∑ v, P3 v * nb W.G P2 v ≤ (aVal W - b) * b := by
      rw [← m3, Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (P30 v)
      rw [hb]; exact nb_le_mass W.G P20 v
    have h7 := ee_add W.G P3 P2
    rw [funext P23] at h7
    rw [m3] at h4
    linarith [sq_nonneg b]
  -- the missed cross mass
  have hdP : r / 2 * min (aVal W) σ + (tVal W / 3 - r / 2) * b ≤ ∑ v, P v * missDelta W v := by
    have h4 : r / 2 * ∑ v, (if r / 2 ≤ missDelta W v then P v else 0) + (tVal W / 3 - r / 2) * b
        ≤ ∑ v, P v * missDelta W v := by
      rw [hb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have g0 := P0 v
      simp only [P2]
      by_cases g1 : tVal W / 3 ≤ missDelta W v
      · rw [ite_eq_left g1, ite_eq_left (ht3.trans g1)]
        have := mul_le_mul_of_nonneg_left g1 g0; linarith
      · rw [ite_eq_right g1]
        by_cases g2 : r / 2 ≤ missDelta W v
        · rw [ite_eq_left g2]
          have := mul_le_mul_of_nonneg_left g2 g0; linarith
        · rw [ite_eq_right g2]
          have := mul_nonneg g0 (missDelta_nn W v); linarith
    have := mul_le_mul_of_nonneg_left Pq (by linarith : 0 ≤ r / 2)
    linarith
  -- failure on `H + P`
  have hfail : (∑ v, P v * missDelta W v) - ee W.G P ≤ aVal W * (WCoord W - aVal W) := by
    obtain ⟨M, hM, hf⟩ := hF
    have h := hM.trans_le (hf.profile (x := fun v => hi W v + P v) (fun v => add_nonneg (hi_nn W v) (P0 v))
      (fun v => by linarith [split W v, P1 v])
      (by rw [Finset.sum_add_distrib, Pm, hi_sum]; unfold tVal aVal; ring))
    have e : (fun v => W.w v - (hi W v + P v)) = fun v => lo W v - P v :=
      funext fun v => by linarith [split W v]
    have hle : ee W.G (fun v => lo W v - P v) ≤ W.uMass := by
      rw [← lo_edges]; unfold ee
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (by norm_num)
      exact mul_le_mul (by linarith [P0 u]) (nb_mono W.G (fun z => by linarith [P0 z]) u)
        (nb_nonneg W.G (fun z => sub_nonneg.mpr (P1 z)) u) (lo_nn W u)
    rw [e] at h
    rcases lt_max_iff.mp h with h | h
    · rw [ee_add, hi_edges, pair_comm] at h
      have e2 : ∑ v, P v * nb W.G (hi W) v = tVal W * aVal W - ∑ v, P v * missDelta W v := by
        rw [← Pm, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by rw [hi_nb]; unfold missDelta; ring
      rw [e2] at h
      have hW := w_identity W hl2
      have ht : tVal W = 1 / 2 - aVal W := by unfold tVal aVal; ring
      rw [ht] at h
      linarith
    · exfalso; linarith [hI.u_hi]
  have hcoef : aVal W / 2 ≤ tVal W / 3 - r / 2 := by unfold tVal aVal; linarith
  have h5 := mul_le_mul_of_nonneg_right hcoef hb0
  have h6 : r / 2 * min (aVal W) σ ≤ aVal W * (WCoord W - 3 * aVal W / 4) := by linarith
  -- divide by `a`
  have ha0 : 0 < B.l - 1 / 2 := by linarith
  have haa : B.l - 1 / 2 ≤ aVal W := by unfold aVal; linarith
  have h7 : aVal W * min 1 (((B.l - 1 / 2) + s) / (B.l - 1 / 2)) ≤ min (aVal W) σ := by
    refine le_min ?_ ?_
    · have := mul_le_mul_of_nonneg_left (min_le_left 1 (((B.l - 1 / 2) + s) / (B.l - 1 / 2))) ha.le
      linarith
    · refine le_trans ?_ hw
      rcases le_total 0 s with g | g
      · have := mul_le_mul_of_nonneg_left (min_le_left 1 (((B.l - 1 / 2) + s) / (B.l - 1 / 2))) ha.le
        linarith
      · have g1 := mul_le_mul_of_nonneg_left (min_le_right 1 (((B.l - 1 / 2) + s) / (B.l - 1 / 2))) ha.le
        have g2 : aVal W * (((B.l - 1 / 2) + s) / (B.l - 1 / 2)) = aVal W + s * (aVal W / (B.l - 1 / 2)) := by
          rw [add_div, div_self ha0.ne']; ring
        have g3 : 1 ≤ aVal W / (B.l - 1 / 2) := (one_le_div ha0).mpr haa
        have g4 := mul_le_mul_of_nonpos_left g3 g
        linarith
  refine le_of_mul_le_mul_left ?_ ha
  have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ r / 2)
  linarith

end DHK4.Cover
