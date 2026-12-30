module

public import DHK4.Cover.Bounds

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free
open scoped BigOperators
 theorem hsplit {k : ℕ} (W : WeightedK4Free k) :
    (∑ v : Fin k, if W.deg v < 1 / 2 then W.w v else 0) +
      (∑ v : Fin k, if ¬ W.deg v < 1 / 2 then W.w v else 0) = 1 := by
  rw [← Finset.sum_add_distrib]
  calc
    (∑ x : Fin k, ((if W.deg x < 1 / 2 then W.w x else 0) +
      (if ¬ W.deg x < 1 / 2 then W.w x else 0))) = ∑ x : Fin k, W.w x := by
        apply Finset.sum_congr rfl
        intro x hx
        by_cases h : W.deg x < 1 / 2
        · rw [ite_eq_left h, ite_eq_right (not_not_intro h)]
          ring
        · rw [ite_eq_right h, ite_eq_left h]
          ring
    _ = 1 := W.w_sum
 theorem hdeg_split {k : ℕ} (W : WeightedK4Free k) (v : Fin k) :
    W.deg v = degL W v + degH W v := by
  unfold WeightedK4Free.deg degL degH
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases ha : W.G.Adj v u
  · by_cases hl : W.deg u < 1 / 2
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · split_ifs <;> simp_all
 theorem hdegH_le {k : ℕ} (W : WeightedK4Free k) (v : Fin k) :
    degH W v ≤ 1 - W.lam := by
  let z : Fin k → ℝ := fun u => if ¬ W.deg u < 1 / 2 then W.w u else 0
  have hz : ∀ u, 0 ≤ z u := by
    intro u
    by_cases h : W.deg u < 1 / 2
    · change 0 ≤ if ¬ (W.deg u < 1 / 2) then W.w u else 0
      rw [ite_eq_right (not_not_intro h)]
    · change 0 ≤ if ¬ (W.deg u < 1 / 2) then W.w u else 0
      rw [ite_eq_left h]
      exact W.w_nonneg u
  have h := nb_le_mass W.G hz v
  have hzsum : (∑ u, z u) = 1 - W.lam := by
    dsimp [z]
    rw [show (∑ u, if ¬ W.deg u < 1 / 2 then W.w u else 0) =
      1 - (∑ u, if W.deg u < 1 / 2 then W.w u else 0) by
      have hs := hsplit W
      nlinarith]
    rfl
  calc
    degH W v = nb W.G z v := by
      unfold degH nb z
      apply Finset.sum_congr rfl
      intro u hu
      by_cases ha : W.G.Adj v u <;> simp [ha]
    _ ≤ ∑ u, z u := h
    _ = 1 - W.lam := hzsum

 theorem lowMiss_eq_D {k : ℕ} (W : WeightedK4Free k) :
    (∑ v : Fin k, if W.deg v < 1 / 2 then W.w v * missDelta W v else 0) = DVal W := by
  unfold missDelta DVal tVal
  unfold WeightedK4Free.lam
  have hcross : (∑ v : Fin k, if W.deg v < 1 / 2 then W.w v * degH W v else 0) = W.vMass := by
    unfold degH WeightedK4Free.vMass
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hl : W.deg v < 1 / 2
    · simp only [ite_eq_left hl]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      by_cases ha : W.G.Adj v u
      · by_cases hh : W.deg u < 1 / 2
        · have hnlu : ¬ ¬ (W.deg u < 1 / 2) := not_not_intro hh
          have hleft : ¬ (W.G.Adj v u ∧ ¬ W.deg u < 1 / 2) := fun h => hnlu h.2
          have hright : ¬ (W.G.Adj v u ∧ W.deg v < 1 / 2 ∧ ¬ W.deg u < 1 / 2) := fun h => hnlu h.2.2
          rw [ite_eq_right hleft, ite_eq_right hright]
          ring
        · have hnlu : ¬ (W.deg u < 1 / 2) := hh
          have hleft : W.G.Adj v u ∧ ¬ W.deg u < 1 / 2 := ⟨ha, hnlu⟩
          have hright : W.G.Adj v u ∧ W.deg v < 1 / 2 ∧ ¬ W.deg u < 1 / 2 := ⟨ha, hl, hnlu⟩
          rw [ite_eq_left hleft, ite_eq_left hright]
      · have hleft : ¬ (W.G.Adj v u ∧ ¬ W.deg u < 1 / 2) := fun h => ha h.1
        have hright : ¬ (W.G.Adj v u ∧ W.deg v < 1 / 2 ∧ ¬ W.deg u < 1 / 2) := fun h => ha h.1
        rw [ite_eq_right hleft, ite_eq_right hright]
        ring
    · simp only [ite_eq_right hl]
      symm
      apply Finset.sum_eq_zero
      intro u hu
      have hright : ¬ (W.G.Adj v u ∧ W.deg v < 1 / 2 ∧ ¬ W.deg u < 1 / 2) := fun h => hl h.2.1
      rw [ite_eq_right hright]
  calc
    (∑ v, if W.deg v < 1 / 2 then W.w v * ((1 - ∑ v, if W.deg v < 1 / 2 then W.w v else 0) - degH W v) else 0) =
      (∑ v, ((if W.deg v < 1 / 2 then W.w v else 0) * (1 - ∑ v, if W.deg v < 1 / 2 then W.w v else 0) -
        (if W.deg v < 1 / 2 then W.w v * degH W v else 0))) := by
          apply Finset.sum_congr rfl
          intro v hv
          by_cases h : W.deg v < 1 / 2
          · simp only [ite_eq_left h]
            ring
          · simp only [ite_eq_right h]
            ring
    _ = (∑ v, if W.deg v < 1 / 2 then W.w v else 0) *
        (1 - ∑ v, if W.deg v < 1 / 2 then W.w v else 0) -
        ∑ v, if W.deg v < 1 / 2 then W.w v * degH W v else 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = (∑ v, if W.deg v < 1 / 2 then W.w v else 0) *
        (1 - ∑ v, if W.deg v < 1 / 2 then W.w v else 0) - W.vMass := by rw [hcross]
 theorem edge_test : DHK4.Cover.EdgeTestSpec := by
  intro k W r hlam hr hedge
  let z : Fin k → ℝ := fun v => if W.deg v < 1 / 2 then W.w v else 0
  let f : Fin k → ℝ := fun v => min 1 (missDelta W v / r)
  have hz : ∀ v, 0 ≤ z v := by
    intro v; dsimp [z]
    by_cases h : W.deg v < 1 / 2
    · rw [ite_eq_left h]; exact W.w_nonneg v
    · rw [ite_eq_right h]
  have hδ : ∀ v, 0 ≤ missDelta W v := by
    intro v
    have h := hdegH_le W v
    unfold missDelta tVal
    nlinarith
  have ha : 0 ≤ aVal W := by unfold aVal; linarith
  have hf0 : ∀ v, 0 ≤ f v := by
    intro v; dsimp [f]
    exact le_min (by norm_num) (div_nonneg (hδ v) (le_of_lt hr))
  have hf1 : ∀ v, f v ≤ 1 := by intro v; exact min_le_left _ _
  have hfd : ∀ v, W.deg v < 1 / 2 → f v ≤ missDelta W v / r := by
    intro v hv; exact min_le_right _ _
  have hsumf : ∀ u v, W.G.Adj u v → W.deg u < 1 / 2 → W.deg v < 1 / 2 → 1 ≤ f u + f v := by
    intro u v huv hu hv
    by_cases hru : r ≤ missDelta W u
    · have heq : f u = 1 := by
        dsimp [f]
        rw [min_eq_left]
        apply (le_div_iff₀ hr).mpr
        simpa using hru
      nlinarith [hf0 v]
    · have hru' : missDelta W u < r := lt_of_not_ge hru
      by_cases hrv : r ≤ missDelta W v
      · have heq : f v = 1 := by
          dsimp [f]
          rw [min_eq_left]
          apply (le_div_iff₀ hr).mpr
          simpa using hrv
        nlinarith [hf0 u]
      · have hrv' : missDelta W v < r := lt_of_not_ge hrv
        have hequ : f u = missDelta W u / r := by
          dsimp [f]
          rw [min_eq_right]
          apply (div_le_iff₀ hr).mpr
          simpa using (le_of_lt hru')
        have heqv : f v = missDelta W v / r := by
          dsimp [f]
          rw [min_eq_right]
          apply (div_le_iff₀ hr).mpr
          simpa using (le_of_lt hrv')
        rw [hequ, heqv]
        have hs : r ≤ missDelta W u + missDelta W v := hedge u v huv hu hv
        have hs' : (1 : ℝ) ≤ (missDelta W u + missDelta W v) / r := by
          apply (le_div_iff₀ hr).mpr
          simpa using hs
        simpa [add_div] using hs' 
  have hzD : (∑ v, z v * missDelta W v) = DVal W := by
    calc
      (∑ v, z v * missDelta W v) = (∑ v, if W.deg v < 1 / 2 then W.w v * missDelta W v else 0) := by
        apply Finset.sum_congr rfl
        intro v hv
        by_cases h : W.deg v < 1 / 2
        · change (if W.deg v < 1 / 2 then W.w v else 0) * missDelta W v =
            if W.deg v < 1 / 2 then W.w v * missDelta W v else 0
          rw [ite_eq_left h, ite_eq_left h]
        · change (if W.deg v < 1 / 2 then W.w v else 0) * missDelta W v =
            if W.deg v < 1 / 2 then W.w v * missDelta W v else 0
          rw [ite_eq_right h, ite_eq_right h]
          ring
      _ = DVal W := lowMiss_eq_D W
  have hdegL : ∀ v, degL W v = nb W.G z v := by
    intro v
    unfold degL nb z
    apply Finset.sum_congr rfl
    intro u hu
    by_cases ha' : W.G.Adj v u
    · by_cases hl' : W.deg u < 1 / 2
      · rw [ite_eq_left ⟨ha', hl'⟩, ite_eq_left ha', ite_eq_left hl']
      · rw [ite_eq_right (by intro h; exact hl' h.2), ite_eq_left ha', ite_eq_right hl']
    · rw [ite_eq_right (by intro h; exact ha' h.1), ite_eq_right ha']
  have hu_eq : W.uMass = ee W.G z := by
    calc
      W.uMass = W.edgeMass (fun v => if W.deg v < 1 / 2 then 1 else 0) := rfl
      _ = ee W.G (fun v => W.w v * (if W.deg v < 1 / 2 then 1 else 0)) := W.edgeMass_eq _
      _ = ee W.G z := by
        congr 2
        funext v
        by_cases h : W.deg v < 1 / 2
        · dsimp [z]
          rw [ite_eq_left h, ite_eq_left h]
          ring
        · dsimp [z]
          rw [ite_eq_right h, ite_eq_right h]
          ring
  have hpair : ∀ v u,
      (if W.G.Adj v u then z v * z u else 0) ≤
        (if W.G.Adj v u then z v * z u * (f v + f u) else 0) := by
    intro v u
    by_cases ha' : W.G.Adj v u
    · by_cases hlv : W.deg v < 1 / 2
      · by_cases hlu : W.deg u < 1 / 2
        · have hs := hsumf v u ha' hlv hlu
          have hp0 : 0 ≤ W.w v * W.w u := mul_nonneg (W.w_nonneg v) (W.w_nonneg u)
          dsimp [z]
          rw [ite_eq_left hlv, ite_eq_left hlu]
          rw [ite_eq_left ha', ite_eq_left ha']
          calc
            W.w v * W.w u = W.w v * W.w u * 1 := by ring
            _ ≤ W.w v * W.w u * (f v + f u) := mul_le_mul_of_nonneg_left hs hp0
        · dsimp [z]
          rw [ite_eq_left hlv, ite_eq_right hlu]
          simp [ha']
      · dsimp [z]
        rw [ite_eq_right hlv]
        simp [ha']
    · simp [ha']
  have hsum_pair :
      (∑ v, ∑ u, if W.G.Adj v u then z v * z u else 0) ≤
        ∑ v, ∑ u, if W.G.Adj v u then z v * z u * (f v + f u) else 0 := by
    apply Finset.sum_le_sum
    intro v hv
    apply Finset.sum_le_sum
    intro u hu
    exact hpair v u
  have hR :
      (∑ v, ∑ u, if W.G.Adj v u then z v * z u * (f v + f u) else 0) =
        (∑ v, z v * f v * nb W.G z v) +
          ∑ v, z v * nb W.G (fun u => z u * f u) v := by
    unfold nb
    have hadd :
        (∑ v, z v * f v * (∑ u, if W.G.Adj v u then z u else 0)) +
          (∑ v, z v * (∑ u, if W.G.Adj v u then z u * f u else 0)) =
        ∑ v, ((z v * f v * (∑ u, if W.G.Adj v u then z u else 0)) +
          (z v * (∑ u, if W.G.Adj v u then z u * f u else 0))) := by
      rw [Finset.sum_add_distrib]
    rw [hadd]
    apply Finset.sum_congr rfl
    intro v hv
    have hpwise : ∀ u,
        (if W.G.Adj v u then z v * z u * (f v + f u) else 0) =
          z v * f v * (if W.G.Adj v u then z u else 0) +
            z v * (if W.G.Adj v u then z u * f u else 0) := by
      intro u
      by_cases ha' : W.G.Adj v u
      · simp [ha']
        ring
      · simp [ha']
    calc
      (∑ u, if W.G.Adj v u then z v * z u * (f v + f u) else 0) =
          ∑ u, (z v * f v * (if W.G.Adj v u then z u else 0) +
            z v * (if W.G.Adj v u then z u * f u else 0)) := by
              apply Finset.sum_congr rfl
              intro u hu
              exact hpwise u
      _ = (∑ u, z v * f v * (if W.G.Adj v u then z u else 0)) +
          ∑ u, z v * (if W.G.Adj v u then z u * f u else 0) := by
            rw [Finset.sum_add_distrib]
      _ = z v * f v * (∑ u, if W.G.Adj v u then z u else 0) +
          z v * (∑ u, if W.G.Adj v u then z u * f u else 0) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hp :
      (∑ v, z v * f v * nb W.G z v) =
        ∑ v, z v * nb W.G (fun u => z u * f u) v := by
    have h := pair_comm W.G z (fun v => z v * f v)
    simpa [mul_assoc] using h.symm
  have huA : W.uMass ≤ ∑ v, z v * f v * degL W v := by
    rw [hu_eq]
    calc
      ee W.G z = (1 / 2 : ℝ) * (∑ v, ∑ u, if W.G.Adj v u then z v * z u else 0) := by
        unfold ee nb
        congr 1
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        by_cases ha' : W.G.Adj v u <;> simp [ha']
      _ ≤ (1 / 2 : ℝ) * (∑ v, ∑ u, if W.G.Adj v u then z v * z u * (f v + f u) else 0) := by
        gcongr
      _ = ∑ v, z v * f v * degL W v := by
        rw [hR]
        simp_rw [hdegL]
        rw [hp]
        ring
  have hterm : ∀ v, z v * (f v * degL W v) ≤
      z v * (aVal W * missDelta W v / r + missDelta W v) := by
    intro v
    by_cases hl : W.deg v < 1 / 2
    · have hs := hdeg_split W v
      have hdl : degL W v ≤ aVal W + missDelta W v := by
        unfold aVal missDelta tVal at *
        nlinarith
      have h1 := mul_le_mul_of_nonneg_left hdl (hf0 v)
      have h2 := mul_le_mul_of_nonneg_left (hfd v hl) ha
      have h3 : f v * missDelta W v ≤ missDelta W v := by
        have hh := mul_le_of_le_one_right (hδ v) (hf1 v)
        simpa [mul_comm] using hh
      have hcore : f v * degL W v ≤ aVal W * missDelta W v / r + missDelta W v := by
        calc
          f v * degL W v ≤ f v * (aVal W + missDelta W v) := h1
          _ = aVal W * f v + f v * missDelta W v := by ring
          _ ≤ aVal W * missDelta W v / r + missDelta W v := by
            have h2' : aVal W * f v ≤ aVal W * missDelta W v / r := by
              convert h2 using 1; ring
            exact add_le_add h2' h3
      dsimp [z]
      rw [ite_eq_left hl]
      exact mul_le_mul_of_nonneg_left hcore (W.w_nonneg v)
    · dsimp [z]
      split_ifs; simp_all
  have hsum_bound :
      (∑ v, z v * (aVal W * missDelta W v / r + missDelta W v)) =
        aVal W * DVal W / r + DVal W := by
    calc
      (∑ v, z v * (aVal W * missDelta W v / r + missDelta W v)) =
          aVal W / r * (∑ v, z v * missDelta W v) + (∑ v, z v * missDelta W v) := by
            have hadd :
                aVal W / r * (∑ v, z v * missDelta W v) +
                  (∑ v, z v * missDelta W v) =
                ∑ v, ((aVal W / r) * (z v * missDelta W v) + z v * missDelta W v) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
            rw [hadd]
            apply Finset.sum_congr rfl
            intro v hv
            ring
      _ = aVal W * DVal W / r + DVal W := by rw [hzD]; ring
  calc
    W.uMass ≤ ∑ v, z v * f v * degL W v := huA
    _ ≤ ∑ v, z v * (aVal W * missDelta W v / r + missDelta W v) := by
      apply Finset.sum_le_sum
      intro v hv
      simpa [mul_assoc] using (hterm v)
    _ = aVal W * DVal W / r + DVal W := hsum_bound
end DHK4.Cover
