module

public import H0Region.Spec

/-! # Choosing the threshold `q` and the part `J` of the low vertices that is moved to the ring -/

@[expose] public section

namespace DenseHalfK4Free
namespace H0R

/-- For a finite weighted family with values `f`, either few points lie above `q1`, or a (split) upper part of mass exactly
`js` is cut off by a threshold `q ≥ q1`. -/
theorem choose_J {k : ℕ} {l f : Fin k → ℝ} (hl : ∀ v, 0 ≤ l v) (q1 : ℝ) {js : ℝ} (hjs : 0 ≤ js) :
    ∃ (J : Fin k → ℝ) (q : ℝ), (∀ v, 0 ≤ J v) ∧ (∀ v, J v ≤ l v) ∧ (∀ v, J v ≠ 0 → q ≤ f v) ∧
      (∀ v, l v - J v ≠ 0 → f v ≤ q) ∧ q1 ≤ q ∧ ∑ v, J v ≤ js ∧ (q = q1 ∨ ∑ v, J v = js) := by
  classical
  let A : ℝ → ℝ := fun q => ∑ v, if q < f v then l v else 0
  by_cases h1 : A q1 ≤ js
  · refine ⟨fun v => if q1 < f v then l v else 0, q1, fun v => ?_, fun v => ?_, fun v h => ?_, fun v h => ?_, le_rfl, h1,
      Or.inl rfl⟩
    · dsimp only; split_ifs; exacts [hl v, le_rfl]
    · dsimp only; split_ifs; exacts [le_rfl, hl v]
    · by_contra hc; exact h (ite_eq_right (by linarith))
    · by_contra hc; push Not at hc; exact h (by simp [hc])
  push Not at h1
  let cand := Finset.univ.filter fun v => q1 < f v ∧ A (f v) ≤ js
  have hne : cand.Nonempty := by
    have h2 : (Finset.univ.filter fun v => q1 < f v).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      have : A q1 = 0 := Finset.sum_eq_zero fun v _ => ite_eq_right fun h => by
        have : v ∈ Finset.univ.filter fun v => q1 < f v := by simp [h]
        rw [hc] at this; simp at this
      linarith
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ f h2
    refine ⟨v, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cand] at hv ⊢
    refine ⟨hv, le_trans (le_of_eq (Finset.sum_eq_zero fun u _ => ite_eq_right fun h => ?_)) hjs⟩
    have := hmax u (by simp; linarith)
    linarith
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image _ f hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cand] at hv0 hmin
  set q := f v0 with hq
  let B : ℝ := ∑ v, if q ≤ f v then l v else 0
  have hB : js ≤ B := by
    by_contra hlt
    push Not at hlt
    have h2 : (Finset.univ.filter fun v => q1 < f v ∧ f v < q).Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      have : A q1 ≤ B := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases h3 : q1 < f v
        · have : q ≤ f v := by
            by_contra h4
            have : v ∈ Finset.univ.filter fun v => q1 < f v ∧ f v < q := by simp [h3]; linarith
            rw [hc] at this; simp at this
          simp [h3, this]
        · rw [ite_eq_right h3]; split_ifs; exacts [hl v, le_rfl]
      linarith
    obtain ⟨v1, hv1, hmax⟩ := Finset.exists_max_image _ f h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hmax
    have h5 : A (f v1) ≤ B := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h3 : f v1 < f v
      · have : q ≤ f v := by
          by_contra h4; push Not at h4
          have := hmax v ⟨lt_trans hv1.1 h3, h4⟩; linarith
        simp [h3, this]
      · rw [ite_eq_right h3]; split_ifs; exacts [hl v, le_rfl]
    have := hmin v1 ⟨hv1.1, by linarith⟩
    linarith [hv1.2]
  have hAB : A q ≤ js := hv0.2
  let D : ℝ := ∑ v, if f v = q then l v else 0
  have hBD : B = A q + D := by
    simp only [B, A, D]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases lt_trichotomy (f v) q with h | h | h
    · simp [not_le.mpr h, not_lt.mpr h.le, h.ne]
    · simp [h]
    · simp [h.le, h, h.ne']
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ A q + s * D = js := by
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun v _ => by split_ifs; exacts [hl v, le_rfl]
    rcases hD0.eq_or_lt with h | h
    · exact ⟨0, le_rfl, zero_le_one, by rw [← h] at hBD ⊢; linarith⟩
    · refine ⟨(js - A q) / D, div_nonneg (by linarith) h.le, (div_le_one h).mpr (by linarith), ?_⟩
      field_simp; ring
  refine ⟨fun v => if q < f v then l v else if f v = q then s * l v else 0, q, fun v => ?_, fun v => ?_, fun v h => ?_,
    fun v h => ?_, hv0.1.le, ?_⟩
  · dsimp only; split_ifs; exacts [hl v, mul_nonneg hs0 (hl v), le_rfl]
  · dsimp only; split_ifs; exacts [le_rfl, mul_le_of_le_one_left (hl v) hs1, hl v]
  · by_contra hc; push Not at hc
    exact h (by dsimp only; rw [ite_eq_right (not_lt.mpr hc.le), ite_eq_right hc.ne])
  · by_contra hc; push Not at hc; exact h (by simp [hc])
  · have : ∑ v, (if q < f v then l v else if f v = q then s * l v else 0) = js := by
      rw [← hs]; simp only [A, D, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : q < f v
      · simp [h, h.ne']
      · by_cases h' : f v = q <;> simp [h, h']
    exact ⟨this.le, Or.inr this⟩

/-- A neighbour of `x` in the profile `Z` whose cost is at most the average. -/
theorem exists_wit {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] {Z f : Fin k → ℝ} (hZ : ∀ v, 0 ≤ Z v)
    (hf : ∀ v, 0 ≤ f v) (x : Fin k) (hx : 0 < nb G Z x) :
    ∃ z, G.Adj x z ∧ nb G Z x * ∑ y, f y * (if G.Adj z y then 0 else 1)
      ≤ ∑ y, f y * min (nb G Z x) (∑ v, Z v - nb G Z y) := by
  by_contra hc
  push Not at hc
  set c : Fin k → ℝ := fun z => ∑ y, f y * (if G.Adj z y then 0 else 1) with hcd
  set R := ∑ y, f y * min (nb G Z x) (∑ v, Z v - nb G Z y) with hR
  -- the average over `N(x)` is at most `R`
  have h1 : ∑ z, loc G Z x z * c z ≤ R := by
    simp only [hcd, Finset.mul_sum]
    rw [Finset.sum_comm, hR]
    refine Finset.sum_le_sum fun y _ => ?_
    have e : ∑ z, loc G Z x z * (f y * (if G.Adj z y then 0 else 1))
        = f y * ∑ z, loc G Z x z * (if G.Adj z y then 0 else 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (hf y)
    · rw [← loc_mass]
      exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (loc_nonneg G hZ x z) (by split_ifs <;> norm_num)
    · unfold nb; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases h : G.Adj z y
      · simp [h, h.symm]
      · have h' : ¬ G.Adj y z := fun q => h q.symm
        simp only [h, h', ite_false, mul_one, sub_zero, loc]; split_ifs; exacts [le_rfl, hZ z]
  have h2 : ∑ z, loc G Z x z * R ≤ ∑ z, loc G Z x z * (nb G Z x * c z) := by
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases h : G.Adj x z
    · exact mul_le_mul_of_nonneg_left (hc z h).le (loc_nonneg G hZ x z)
    · simp [loc, h]
  have h3 : ∑ z, loc G Z x z * R < ∑ z, loc G Z x z * (nb G Z x * c z) := by
    refine lt_of_le_of_ne h2 fun heq => ?_
    have h4 : ∀ z ∈ Finset.univ, loc G Z x z * R = loc G Z x z * (nb G Z x * c z) :=
      (Finset.sum_eq_sum_iff_of_le fun z _ => by
        by_cases h : G.Adj x z
        · exact mul_le_mul_of_nonneg_left (hc z h).le (loc_nonneg G hZ x z)
        · simp [loc, h]).mp heq
    have h5 : nb G Z x = 0 := by
      rw [← loc_mass]
      refine Finset.sum_eq_zero fun z hz => ?_
      by_contra hne
      have := mul_left_cancel₀ hne (h4 z hz)
      exact absurd this (ne_of_lt (hc z (loc_adj G hne).1))
    linarith
  rw [← Finset.sum_mul, loc_mass] at h3
  have h6 : ∑ z, loc G Z x z * (nb G Z x * c z) = nb G Z x * ∑ z, loc G Z x z * c z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [h6] at h3
  have := mul_le_mul_of_nonneg_left h1 hx.le
  linarith

end H0R
end DenseHalfK4Free
