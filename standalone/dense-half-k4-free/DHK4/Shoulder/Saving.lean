module

public import DHK4.Shoulder.Inner

/-! The saving in the neighbourhood of a high vertex (paper (18)), and cuts at high vertices. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ}

/-- Summing a symmetric edge condition. -/
theorem edge_sum_le (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] {y c : Fin k → ℝ} {q : ℝ}
    (hy : ∀ i, 0 ≤ y i) (h : ∀ i j, y i ≠ 0 → y j ≠ 0 → G.Adj i j → c i + c j ≤ q) :
    ∑ i, y i * (nb G y i * c i) ≤ q * ee G y := by
  have h1 := pair_comm G (fun i => y i * c i) y
  have h2 : (∑ i, (y i * c i) * nb G y i) + ∑ i, y i * nb G (fun j => y j * c j) i ≤
      q * ∑ i, y i * nb G y i := by
    unfold nb
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs with ha
    · by_cases hi : y i = 0
      · simp [hi]
      by_cases hj : y j = 0
      · simp [hj]
      have := mul_le_mul_of_nonneg_left (h i j hi hj ha) (mul_nonneg (hy i) (hy j))
      linarith
    · simp
  have h3 : ∑ i, y i * (nb G y i * c i) = ∑ i, (y i * c i) * nb G y i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h3]
  unfold ee
  linarith

/-- Mantel with a linear penalty: adjacent vertices carry penalties of sum at least `β`. -/
theorem weighted_mantel (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] {y z : Fin k → ℝ}
    {f β : ℝ} (hy : ∀ i, 0 ≤ y i) (hT : TriFreeOn G y) (hz : ∀ i, y i ≠ 0 → 0 ≤ z i)
    (hf : 0 ≤ f) (hβ : 0 ≤ β)
    (h : ∀ i j, y i ≠ 0 → y j ≠ 0 → G.Adj i j → β ≤ z i + z j) :
    ee G y - f * ∑ i, y i * z i ≤ ((∑ i, y i) - f * β) ^ 2 / 4 := by
  set x := ∑ i, y i with hx
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun i _ => hy i
  rcases hx0.eq_or_lt with h0 | hpos
  · have hall : ∀ i, y i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy i).mp h0.symm i (Finset.mem_univ i)
    have e1 : ee G y = 0 := by unfold ee; simp [hall]
    have e2 : ∑ i, y i * z i = 0 := Finset.sum_eq_zero fun i _ => by rw [hall i, zero_mul]
    rw [e1, e2, mul_zero, sub_zero]
    positivity
  let z' : Fin k → ℝ := fun i => min (z i) β
  have hz' : ∀ i, y i ≠ 0 → 0 ≤ z' i := fun i hi => le_min (hz i hi) hβ
  have hz'β : ∀ i, z' i ≤ β := fun i => min_le_right _ _
  have h' : ∀ i j, y i ≠ 0 → y j ≠ 0 → G.Adj i j → β ≤ z' i + z' j := by
    intro i j hi hj ha
    have h1 := h i j hi hj ha
    have h2 := hz' i hi
    have h3 := hz' j hj
    change β ≤ min (z i) β + min (z j) β
    rcases le_total (z i) β with q | q <;> rcases le_total (z j) β with q' | q'
    · rw [min_eq_left q, min_eq_left q']; exact h1
    · rw [min_eq_right q']; change 0 ≤ min (z i) β at h2; linarith
    · rw [min_eq_right q]; change 0 ≤ min (z j) β at h3; linarith
    · rw [min_eq_right q]; change 0 ≤ min (z j) β at h3; linarith
  -- two edge sums
  have E3 := edge_sum_le G (c := nb G y) (q := x) hy (by
    intro i j hi hj ha
    unfold nb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : y u = 0
    · simp [hu]
    by_cases h1 : G.Adj i u
    · have h2 : ¬ G.Adj j u := fun h2 => hT i j u hi hj hu ha h1 h2
      simp [h1, h2]
    · split_ifs
      · simp
      · simpa using hy u)
  have E2 := edge_sum_le G (c := fun i => -z' i) (q := -β) hy (by
    intro i j hi hj ha
    have := h' i j hi hj ha
    linarith)
  have hS : ∑ i, y i * z' i ≤ ∑ i, y i * z i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hy i)
  have hee : ∑ i, y i * nb G y i = 2 * ee G y := by unfold ee; ring
  -- the pointwise square
  have hpt : 0 ≤ ∑ i, y i * ((nb G y i - (x - f * β) / 2) ^ 2 -
      f * z' i * (2 * nb G y i - x)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : y i = 0
    · rw [hi, zero_mul]
    refine mul_nonneg (hy i) ?_
    set d := nb G y i
    have h1 := hz' i hi
    have h2 := hz'β i
    rcases le_total (2 * d) x with q | q
    · have := mul_nonneg (mul_nonneg hf h1) (sub_nonneg.mpr q)
      linarith [sq_nonneg (d - (x - f * β) / 2)]
    · have := mul_nonneg (mul_nonneg hf (sub_nonneg.mpr h2)) (sub_nonneg.mpr q)
      have e : (d - (x - f * β) / 2) ^ 2 - f * β * (2 * d - x) =
          (d - x / 2 - f * β / 2) ^ 2 := by ring
      linarith [sq_nonneg (d - x / 2 - f * β / 2)]
  have hsum : ∑ i, y i * ((nb G y i - (x - f * β) / 2) ^ 2 - f * z' i * (2 * nb G y i - x)) =
      (∑ i, y i * (nb G y i * nb G y i)) - (x - f * β) * (∑ i, y i * nb G y i) +
      ((x - f * β) / 2) ^ 2 * (∑ i, y i) + 2 * f * (∑ i, y i * (nb G y i * -z' i)) +
      f * x * ∑ i, y i * z' i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, hee, ← hx] at hpt
  have E2' := mul_le_mul_of_nonneg_left E2 (by linarith : 0 ≤ 2 * f)
  have key : x * (ee G y - f * ∑ i, y i * z' i) ≤ x * ((x - f * β) ^ 2 / 4) := by linarith
  have := le_of_mul_le_mul_left key hpos
  linarith [mul_le_mul_of_nonneg_left hS hf]

variable (W : WeightedK4Free k)

/-- High neighbours of `v`, as a profile. -/
noncomputable def nbH (v u : Fin k) : ℝ := if W.G.Adj v u then hi W u else 0

theorem nbH_nn (v u : Fin k) : 0 ≤ nbH W v u := by
  unfold nbH
  split_ifs
  · exact hi_nn W u
  · exact le_rfl

theorem nbH_mass (v : Fin k) : ∑ u, nbH W v u = degH W v := by rw [← hi_nb]; rfl

theorem nbH_supp {v u : Fin k} (h : nbH W v u ≠ 0) : W.G.Adj v u ∧ ¬ W.deg u < 1 / 2 := by
  unfold nbH hi at h
  split_ifs at h with h1 h2
  · exact absurd rfl h
  · exact ⟨h1, h2⟩
  · exact absurd rfl h

theorem nbL_supp {v u : Fin k} (h : nbL W v u ≠ 0) : W.G.Adj v u := by
  unfold nbL at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

/-- Paper (18): the saving of the profile `A + f J` in `N(v)`; `l` is any lower bound for the
low mass of `J` missed by a high neighbour. -/
theorem saving {τ : ℝ} (hτ : TauGe W τ) (v : Fin k) (f : ℝ) (hf : 0 ≤ f) :
    f ^ 2 * ((τ - missM W v) * (degL W v - (τ - missM W v)) - ee W.G (nbL W v)) ≤
      (degH W v + f * degL W v) ^ 2 / 4 -
        ee W.G (fun u => nbH W v u + f * nbL W v u) := by
  set A := nbH W v
  set J := nbL W v
  set B := degL W v with hB
  set x := degH W v with hx
  have hA0 := nbH_nn W v
  have hJ0 := nbL_nn W v
  have hP0 : ∀ u, 0 ≤ A u + f * J u := fun u => add_nonneg (hA0 u) (mul_nonneg hf (hJ0 u))
  have hsupp : ∀ u, A u + f * J u ≠ 0 → W.G.Adj v u := by
    intro u hu
    by_contra ha
    have h1 : A u = 0 := by by_contra q; exact ha (nbH_supp W q).1
    have h2 : J u = 0 := by by_contra q; exact ha (nbL_supp W q)
    exact hu (by rw [h1, h2]; ring)
  have hmass : ∑ u, (A u + f * J u) = x + f * B := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, nbH_mass, nbL_mass]
  have hman := mantel W.G hP0 (W.triFree_nbhd v hsupp)
  rw [hmass] at hman
  have hf2 : 0 ≤ f ^ 2 := sq_nonneg f
  have hB0 : 0 ≤ B := by rw [hB, ← nbL_mass]; exact Finset.sum_nonneg fun u _ => hJ0 u
  have heJ := ee_nonneg W.G hJ0
  set l := τ - missM W v with hl
  rcases le_or_gt l 0 with hl0 | hl0
  · have : l * (B - l) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl0 (by linarith)
    have := mul_nonneg hf2 (by linarith : 0 ≤ -(l * (B - l) - ee W.G J))
    linarith
  -- the missed mass inside `J`
  let m : Fin k → ℝ := fun a => B - nb W.G J a
  have hm : ∀ a, A a ≠ 0 → l ≤ m a := by
    intro a ha
    have h1 := inner_deg W hτ v a (nbH_supp W ha).1
    change τ - (W.lam - degL W v) ≤ degL W v - nb W.G (nbL W v) a
    linarith
  have hmm : ∀ a c, A a ≠ 0 → A c ≠ 0 → W.G.Adj a c → B ≤ m a + m c := by
    intro a c ha hc hac
    have h1 : nb W.G J a + nb W.G J c ≤ B := by
      rw [hB, ← nbL_mass]
      unfold nb
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : J u = 0
      · have hu' : nbL W v u = 0 := hu
        rw [hu, hu']; simp
      by_cases h1 : W.G.Adj a u
      · have h2 : ¬ W.G.Adj c u := fun h2 =>
          W.no_k4 (nbH_supp W ha).1 (nbH_supp W hc).1 (nbL_supp W hu) hac h1 h2
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      · rw [ite_eq_right h1, zero_add]
        split_ifs
        · exact le_rfl
        · exact hJ0 u
    change B ≤ (B - nb W.G J a) + (B - nb W.G J c)
    linarith
  set d := min l (B / 2) with hd
  have hdl : d ≤ l := min_le_left _ _
  have hdB : d ≤ B / 2 := min_le_right _ _
  have hTA : TriFreeOn W.G A := W.triFree_nbhd v fun u hu => (nbH_supp W hu).1
  have hw := weighted_mantel W.G (z := fun a => m a - d) (f := f) (β := B - 2 * d) hA0 hTA
    (fun a ha => by linarith [hm a ha]) hf (by linarith)
    (fun a c ha hc hac => by linarith [hmm a c ha hc hac])
  have hcross : ∑ a, A a * nb W.G (fun u => f * J u) a = f * (x * B - ∑ a, A a * m a) := by
    have : ∑ a, A a * m a = x * B - ∑ a, A a * nb W.G J a := by
      rw [hx, ← nbH_mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by change A a * (B - _) = A a * B - _; ring
    simp_rw [nb_smul]
    rw [this, show f * (x * B - (x * B - ∑ a, A a * nb W.G J a)) = f * ∑ a, A a * nb W.G J a by ring,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hzs : ∑ a, A a * (m a - d) = (∑ a, A a * m a) - x * d := by
    rw [hx, ← nbH_mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by change A a * _ = _ - A a * d; ring
  rw [hzs, nbH_mass, ← hx] at hw
  have hee := ee_add W.G A (fun u => f * J u)
  rw [ee_smul, hcross] at hee
  rw [hee]
  have hdq : l * (B - l) ≤ d * (B - d) := by
    rcases le_total l (B / 2) with q | q
    · rw [hd, min_eq_left q]
    · rw [hd, min_eq_right q]; nlinarith [sq_nonneg (l - B / 2)]
  have := mul_le_mul_of_nonneg_left hdq hf2
  linarith

/-- `highT` against the largest excess. -/
theorem highT_le_x {b : ℝ} (hb : ∀ u, W.deg u - 1 / 2 ≤ b) (v : Fin k) :
    highT W v ≤ degH W v * b := by
  unfold highT degH
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_left (hb u) (W.w_nonneg u)
  · rw [zero_mul]

theorem missM_eq (v : Fin k) :
    missM W v = aVal W + (degH W v - (W.deg v - 1 / 2)) := by
  unfold missM aVal
  linarith [degH_add_degL W v]

/-- A high vertex with a high neighbour misses at least `τ - (a + X)`. -/
theorem nonisolated_miss {τ X : ℝ} (hτ : TauGe W τ)
    (hX : ∀ u, ¬ W.deg u < 1 / 2 → degH W u ≤ X) (v : Fin k) (hv : ¬ W.deg v < 1 / 2)
    (hx : 0 < degH W v) : τ - (aVal W + X) ≤ missM W v := by
  have : ∃ u, nbH W v u ≠ 0 := by
    by_contra h
    push Not at h
    rw [← nbH_mass, Finset.sum_eq_zero fun u _ => h u] at hx
    exact lt_irrefl _ hx
  obtain ⟨u, hu⟩ := this
  obtain ⟨ha, hu2⟩ := nbH_supp W hu
  have h1 := high_edge_miss_ge W τ hτ hv hu2 ha
  have h2 := missM_eq W u
  linarith [hX u hu2]

/-- The high neighbours of `v` all miss `τ - M(v)`, which is paid by `D`. -/
theorem miss_budget {τ M0 : ℝ} (hτ : TauGe W τ)
    (hM : ∀ u, ¬ W.deg u < 1 / 2 → M0 ≤ missM W u) (v : Fin k) (hv : ¬ W.deg v < 1 / 2) :
    degH W v * (τ - missM W v - M0) ≤ DVal W - tVal W * M0 := by
  have h1 : DVal W - tVal W * M0 = ∑ u, hi W u * (missM W u - M0) := by
    rw [← high_missing W, ← hi_sum W, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h1, ← nbH_mass, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hu : W.deg u < 1 / 2
  · have h0 : hi W u = 0 := by unfold hi; rw [ite_eq_left hu]
    unfold nbH
    rw [h0, ite_self, zero_mul, zero_mul]
  · have h2 := hM u hu
    have h3 := hi_nn W u
    unfold nbH
    split_ifs with ha
    · exact mul_le_mul_of_nonneg_left
        (by linarith [high_edge_miss_ge W τ hτ hv hu ha]) h3
    · rw [zero_mul]; exact mul_nonneg h3 (by linarith)

end DHK4.Shoulder
