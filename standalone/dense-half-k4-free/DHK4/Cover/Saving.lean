module

public import DHK4.Shoulder.CoverFloor
public import DHK4.Cover.WalkVec

/-! # The large-cover saving at a high root, UPPER_PROOF section 4 (6) -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free DHK4.Cover.Parts DHK4.Shoulder DHK4.Cover.Walk
open scoped BigOperators

/-- Mantel with a linear penalty `q`, nonnegative on edges and at least `-γ` at vertices.
Proof: at a vertex of largest `d - f q` every edge has an end outside its neighbourhood. -/
theorem penalty_mantel {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] {A q : Fin k → ℝ}
    (hA : ∀ v, 0 ≤ A v) (hT : TriFreeOn G A) {f γ : ℝ} (hf : 0 ≤ f) (hγ : 0 ≤ γ)
    (h1 : ∀ u, A u ≠ 0 → -γ ≤ q u) (h2 : ∀ u z, A u ≠ 0 → A z ≠ 0 → G.Adj u z → 0 ≤ q u + q z) :
    ee G A ≤ (∑ v, A v) ^ 2 / 4 + f * ∑ v, A v * q v + f ^ 2 * γ ^ 2 := by
  by_cases hne : ∀ v, A v = 0
  · have : ee G A = 0 := by unfold ee; simp [hne]
    rw [this]; simp only [hne, zero_mul, Finset.sum_const_zero]
    have := mul_nonneg (sq_nonneg f) (sq_nonneg γ); linarith
  push Not at hne
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun v => A v ≠ 0)
    (fun v => nb G A v - f * q v) ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩⟩
  have hyA := (Finset.mem_filter.mp hy).2
  set D := loc G A y with hD
  have D0 : ∀ v, 0 ≤ D v := loc_nonneg G hA y
  let C : Fin k → ℝ := fun v => A v - D v
  have C0 : ∀ v, 0 ≤ C v := fun v => by
    have := hA v
    simp only [C, hD, loc]; split_ifs <;> linarith
  have CA : ∀ v, C v ≠ 0 → A v ≠ 0 := fun v hv h => hv (by
    have := D0 v; have := C0 v; simp only [C] at this ⊢; linarith)
  set x := ∑ v, A v with hx
  set d := nb G A y with hd
  have mD : ∑ v, D v = d := loc_mass G A y
  have mC : ∑ v, C v = x - d := by rw [← mD, hx, ← Finset.sum_sub_distrib]
  have hdx : d ≤ x := nb_le_mass G hA y
  have hDD : ee G D = 0 := ee_zero G fun a b ha hb hab =>
    hT y a b hyA (loc_adj G ha).2 (loc_adj G hb).2 (loc_adj G ha).1 (loc_adj G hb).1 hab
  -- all edges are seen from `C`
  have he : ee G A ≤ cr G C A := by
    have e1 : A = fun v => D v + C v := funext fun v => by simp only [C]; ring
    have h3 : cr G A A = 2 * ee G A := ee_self G A
    have h4 : cr G A A = cr G D A + cr G C A := by
      have := cr_add_left G D C A
      rwa [← e1] at this
    have h5 : cr G D A = 2 * ee G D + cr G C D := by
      have := cr_add_right G D C D
      rw [← e1, ee_self, cr_comm G D C] at this; exact this
    have h6 : cr G C D ≤ cr G C A := by
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (nb_mono G (fun u => ?_) v) (C0 v)
      have := C0 u; simp only [C] at this; linarith
    linarith
  have h7 : cr G C A ≤ (d - f * q y) * (x - d) + f * ∑ v, C v * q v := by
    rw [← mC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : C v = 0
    · simp [hv]
    · have := hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, CA v hv⟩)
      have := mul_le_mul_of_nonneg_left this (C0 v)
      linarith
  obtain ⟨m, hm⟩ : ∃ m, m = min (q y) γ := ⟨_, rfl⟩
  have hm1 : m ≤ q y := hm ▸ min_le_left _ _
  have hm2 : m ≤ γ := hm ▸ min_le_right _ _
  have hm3 : -γ ≤ m := hm ▸ le_min (h1 y hyA) (by linarith)
  have h8 : -(m * d) ≤ ∑ v, D v * q v := by
    rw [← mD, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : D v = 0
    · simp [hv]
    · have ha := loc_adj G hv
      have : -(q v) ≤ m := hm ▸ le_min (by linarith [h2 y v hyA ha.2 ha.1]) (by linarith [h1 v ha.2])
      have := mul_le_mul_of_nonneg_left this (D0 v)
      linarith
  have h9 : ∑ v, C v * q v = ∑ v, A v * q v - ∑ v, D v * q v := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by simp only [C]; ring
  rw [h9] at h7
  have h10 := mul_le_mul_of_nonneg_left h8 hf
  have h11 := mul_nonneg hf (mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hdx))
  have h12 : m ^ 2 ≤ γ ^ 2 := sq_le_sq' hm3 hm2
  have h13 := mul_le_mul_of_nonneg_left h12 (sq_nonneg f)
  have h14 := sq_nonneg ((x - 2 * d) / 2 + f * m)
  linarith

variable {k : ℕ} (W : WeightedK4Free k)

/-- The high and low parts of the neighbourhood of `v`. -/
noncomputable def Hv (v u : Fin k) : ℝ := loc W.G (hi W) v u
noncomputable def Jv (v u : Fin k) : ℝ := loc W.G (lo W) v u

theorem Hv_nn (v u : Fin k) : 0 ≤ Hv W v u := loc_nonneg W.G (hi_nn W) v u
theorem Jv_nn (v u : Fin k) : 0 ≤ Jv W v u := loc_nonneg W.G (lo_nn W) v u
theorem Hv_mass (v : Fin k) : ∑ u, Hv W v u = degH W v := by rw [← hi_nb]; rfl
theorem Jv_mass (v : Fin k) : ∑ u, Jv W v u = degL W v := by rw [← lo_nb]; rfl

theorem Jv_eq (v : Fin k) : (fun u => if W.G.Adj v u ∧ W.deg u < 1 / 2 then W.w u else 0) = Jv W v := by
  funext u; unfold Jv loc lo
  by_cases h1 : W.G.Adj v u <;> by_cases h2 : W.deg u < 1 / 2 <;>
    simp only [h1, h2, ite_true, ite_false, and_true, and_false, and_self]

theorem Pf_eq (v : Fin k) (f : ℝ) :
    (fun u => if W.G.Adj v u then (if W.deg u < 1 / 2 then f * W.w u else W.w u) else 0)
      = fun u => Hv W v u + f * Jv W v u := by
  funext u; unfold Hv Jv loc lo hi
  by_cases h1 : W.G.Adj v u <;> by_cases h2 : W.deg u < 1 / 2 <;>
    simp only [h1, h2, ite_true, ite_false, mul_zero, zero_add, add_zero]

theorem Jv_low {v u : Fin k} (h : Jv W v u ≠ 0) : W.G.Adj v u ∧ W.deg u < 1 / 2 :=
  ⟨(loc_adj W.G h).1, lo_low W (loc_adj W.G h).2⟩

theorem saving_base : SavingBaseSpec := by
  intro k W v σ f hv hf0 hf1 hσ xv Bv b' eJ
  have exv : xv = degH W v := rfl
  have eBv : Bv = degL W v := rfl
  have eb : b' = min σ (Bv / 2) := rfl
  have eeJ : eJ = ee W.G (Jv W v) := by rw [← Jv_eq]
  clear_value xv Bv b' eJ
  rw [Pf_eq, ee_add' W.G (Hv W v), ee_smul, cr_smul_right, ← eeJ]
  -- the low mass of `J` missed by a high neighbour
  let q : Fin k → ℝ := fun u => Bv / 2 - nb W.G (Jv W v) u
  have hcr : cr W.G (Hv W v) (Jv W v) = xv * Bv / 2 - ∑ u, Hv W v u * q u := by
    unfold cr
    rw [exv, ← Hv_mass, mul_div_assoc, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by simp only [q]; ring
  have hmiss : ∀ u, Hv W v u ≠ 0 → σ ≤ Bv - nb W.G (Jv W v) u := by
    intro u hu
    have hvu := (loc_adj W.G hu).1
    let S : Finset (Fin k) := Finset.univ.filter fun z => (W.G.Adj v z ∧ W.deg z < 1 / 2) ∧ ¬ W.G.Adj u z
    have h := hσ S (fun z hz => (Finset.mem_filter.mp hz).2.1) (fun a c hac ha hc ha' hc' => by
      by_contra hn
      push Not at hn
      have g1 : W.G.Adj u a := by
        by_contra h; exact hn.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ha, ha'⟩, h⟩)
      have g2 : W.G.Adj u c := by
        by_contra h; exact hn.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hc, hc'⟩, h⟩)
      exact W.no_k4 hvu ha hc g1 g2 hac)
    refine h.trans (le_of_eq ?_)
    unfold coverWeight
    rw [Finset.sum_filter, eBv, ← Jv_mass]
    unfold nb
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold Jv loc lo
    by_cases a1 : W.G.Adj v z <;> by_cases a2 : W.deg z < 1 / 2 <;> by_cases a3 : W.G.Adj u z <;>
      simp only [a1, a2, a3, ite_true, ite_false, and_true, and_false, not_true_eq_false,
        not_false_eq_true, and_self, sub_self, sub_zero]
  have hb1 : b' ≤ σ := eb ▸ min_le_left _ _
  have hb2 : b' ≤ Bv / 2 := eb ▸ min_le_right _ _
  have key := penalty_mantel W.G (A := Hv W v) (q := q) (f := f) (γ := Bv / 2 - b') (Hv_nn W v)
    (W.triFree_nbhd v fun u hu => (loc_adj W.G hu).1) hf0 (by linarith)
    (fun u hu => by have := hmiss u hu; simp only [q]; linarith)
    (fun u z hu hz huz => by
      have hvu := (loc_adj W.G hu).1; have hvz := (loc_adj W.G hz).1
      have : nb W.G (Jv W v) u + nb W.G (Jv W v) z ≤ Bv := by
        rw [eBv, ← Jv_mass]; unfold nb
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have hy := Jv_nn W v y
        by_cases hy0 : Jv W v y = 0
        · simp [hy0]
        by_cases a1 : W.G.Adj u y
        · have a2 : ¬ W.G.Adj z y := fun a2 => W.no_k4 hvu hvz (Jv_low W hy0).1 huz a1 a2
          simp [a1, a2]
        · simp only [a1, ite_false, zero_add]; split_ifs; exacts [le_rfl, hy]
      simp only [q]; linarith)
  rw [Hv_mass, ← exv] at key
  rw [hcr]
  linarith

end DHK4.Cover
