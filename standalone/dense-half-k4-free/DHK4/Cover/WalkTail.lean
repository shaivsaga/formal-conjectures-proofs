module

public import DHK4.Cover.WalkMass

/-! # Ordered tail sums and the averaged choice of a pivot -/

@[expose] public section

namespace DHK4.Cover.Walk
open DenseHalfK4Free
open scoped BigOperators

theorem max_step {a b : ℝ} (hb : 0 ≤ b) :
    max 0 a ^ 2 / 2 + b * max 0 a ≤ max 0 (a + b) ^ 2 / 2 := by
  rcases le_total a 0 with h | h
  · rw [max_eq_left h]
    have := sq_nonneg (max 0 (a + b))
    linarith
  · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ a + b)]
    nlinarith [sq_nonneg b]

open Classical in
/-- Left sums of a nonnegative weight in the deletion order are below the integral. -/
theorem tail_sum {k : ℕ} (M b : Fin k → ℝ) (hb : ∀ v, 0 ≤ b v) (p : ℝ) (s : Finset (Fin k)) :
    ∑ x ∈ s, b x * max 0 ((∑ y ∈ s, if pre M y x then b y else 0) - p)
      ≤ (max 0 ((∑ x ∈ s, b x) - p) ^ 2 - max 0 (-p) ^ 2) / 2 := by
  induction s using Finset.induction_on_max_value (fun x => toLex (M x, x)) with
  | empty => simp
  | insert a s ha hmax ih =>
    have h1 : ∀ x ∈ s, pre M x a := by
      intro x hx
      have h := hmax x hx
      rw [Prod.Lex.toLex_le_toLex] at h
      rcases h with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, lt_of_le_of_ne h' (fun e => ha (e ▸ hx))⟩
    have h2 : ∀ x ∈ s, ¬ pre M a x := by
      intro x hx h
      have h3 := h1 x hx
      unfold pre at h h3
      rcases h with h | ⟨h, h'⟩ <;> rcases h3 with h3 | ⟨h3, h3'⟩
      · linarith
      · linarith
      · linarith
      · exact lt_asymm h' h3'
    have h4 : ¬ pre M a a := by
      rintro (h | ⟨_, h⟩)
      · exact lt_irrefl _ h
      · exact lt_irrefl _ h
    have e1 : (∑ y ∈ insert a s, if pre M y a then b y else 0) = ∑ y ∈ s, b y := by
      rw [Finset.sum_insert ha, ite_eq_right h4, zero_add]
      exact Finset.sum_congr rfl fun y hy => ite_eq_left (h1 y hy)
    have e2 : ∑ x ∈ s, b x * max 0 ((∑ y ∈ insert a s, if pre M y x then b y else 0) - p)
        = ∑ x ∈ s, b x * max 0 ((∑ y ∈ s, if pre M y x then b y else 0) - p) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_insert ha, ite_eq_right (h2 x hx), zero_add]
    have e0 := Finset.sum_insert
      (f := fun x => b x * max 0 ((∑ y ∈ insert a s, if pre M y x then b y else 0) - p)) ha
    rw [e0]
    rw [e1, e2, Finset.sum_insert ha]
    have h5 := max_step (a := (∑ x ∈ s, b x) - p) (hb a)
    have e3 : (∑ x ∈ s, b x) - p + b a = b a + ∑ x ∈ s, b x - p := by ring
    rw [e3] at h5
    linarith

/-- Some neighbour of `x` in `Z` misses at most the average. -/
theorem exists_pivot {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] {Z f : Fin k → ℝ}
    (hZ : ∀ v, 0 ≤ Z v) (hf : ∀ v, 0 ≤ f v) (x : Fin k) (hpos : 0 < nb G Z x) :
    ∃ z, G.Adj x z ∧ Z z ≠ 0 ∧
      nb G Z x * ∑ y, f y * (if G.Adj z y then 0 else 1) ≤ ∑ y, f y * ((∑ v, Z v) - nb G Z y) := by
  by_contra hcon
  push Not at hcon
  set T := ∑ y, f y * ((∑ v, Z v) - nb G Z y) with hT
  let c : Fin k → ℝ := fun z => ∑ y, f y * (if G.Adj z y then 0 else 1)
  have h1 : ∀ z, loc G Z x z * T ≤ loc G Z x z * (nb G Z x * c z) := by
    intro z
    by_cases h : loc G Z x z = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hcon z (loc_adj G h).1 (loc_adj G h).2).le (loc_nonneg G hZ x z)
  have hex : ∃ z, loc G Z x z ≠ 0 := by
    by_contra h; push Not at h
    have : nb G Z x = 0 := by rw [← loc_mass]; exact Finset.sum_eq_zero fun z _ => h z
    linarith
  obtain ⟨z0, hz0⟩ := hex
  have h2 : ∑ z, loc G Z x z * T < ∑ z, loc G Z x z * (nb G Z x * c z) :=
    Finset.sum_lt_sum (fun z _ => h1 z) ⟨z0, Finset.mem_univ _,
      mul_lt_mul_of_pos_left (hcon z0 (loc_adj G hz0).1 (loc_adj G hz0).2)
        (lt_of_le_of_ne (loc_nonneg G hZ x z0) (Ne.symm hz0))⟩
  rw [← Finset.sum_mul, loc_mass] at h2
  have h3 : ∑ z, loc G Z x z * (nb G Z x * c z) = nb G Z x * ∑ z, loc G Z x z * c z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [h3] at h2
  have h4 : ∑ z, loc G Z x z * c z ≤ T := by
    simp only [c, Finset.mul_sum]
    rw [Finset.sum_comm, hT]
    refine Finset.sum_le_sum fun y _ => ?_
    have e : f y * ((∑ v, Z v) - nb G Z y) = ∑ v, f y * (Z v - if G.Adj y v then Z v else 0) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]; rfl
    rw [e]
    refine Finset.sum_le_sum fun v _ => ?_
    have h5 : loc G Z x v * (if G.Adj v y then 0 else 1) ≤ Z v - if G.Adj y v then Z v else 0 := by
      unfold loc
      by_cases h6 : G.Adj v y
      · simp [h6, h6.symm]
      · have h7 : ¬ G.Adj y v := fun q => h6 q.symm
        simp only [h6, h7, ite_false, mul_one, sub_zero]
        split_ifs; exacts [le_rfl, hZ v]
    have := mul_le_mul_of_nonneg_left h5 (hf y)
    linarith
  exact absurd (mul_le_mul_of_nonneg_left h4 hpos.le) (not_le.mpr h2)

end DHK4.Cover.Walk
