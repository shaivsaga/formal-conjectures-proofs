module

public import BSharpCap.CapCheckSound

/-!
# From a vertex of a failing graph to a closed cap

`cap_closed`: an accepted certificate (`checkB` or `checkC`) proves the claim of one cap plane for all weighted K4-free graphs.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace Cap

open WeightedK4Free

variable {k : ℕ}

/-- A split with weight `α` on all of `N(y)` and `p` on the rest. -/
theorem split1 {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (y : Fin k) {α p : ℝ} (a0 : 0 ≤ α) (a1 : α ≤ 1)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (hm : α * W.deg y + p * (1 - W.deg y) = 1 / 2) :
    (425 / 6498 : ℝ) < max
      (α ^ 2 * ee W.G (W.nbh y) + p * (α * (W.deg y * (1 - W.deg y) - mis W y (W.nbh y))) + p ^ 2 * eZ W y)
      ((1 - α) ^ 2 * ee W.G (W.nbh y) + (1 - p) * ((1 - α) * (W.deg y * (1 - W.deg y) - mis W y (W.nbh y)))
        + (1 - p) ^ 2 * eZ W y) := by
  let O : Fin k → ℝ := fun _ => 0
  have hx := W.nbh_nonneg y
  have key := split hF y (S := comb (W.nbh y) O O α 0 0) (S' := comb (W.nbh y) O O (1 - α) 0 0)
    (fun u => by simp only [comb, O]; have := mul_nonneg a0 (hx u); linarith)
    (fun u => by simp only [comb, O]; have := mul_nonneg (sub_nonneg.mpr a1) (hx u); linarith)
    (fun u => by simp only [comb, O]; ring) p0 p1 (by rw [sum_comb, W.nbh_mass]; linarith)
  rw [side_eq, side_eq, ee_comb, ee_comb, mis_comb, mis_comb, sum_comb, sum_comb, W.nbh_mass] at key
  refine key.trans_le (max_le_max (le_of_eq ?_) (le_of_eq ?_)) <;> ring

/-- The type of a vertex, with `S` replaced by `S + (M₁ - m)/2`. `δ = (M₁ - m)/2`. -/
theorem pt_of_vertex {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (y : Fin k) {f : Fam} {z S : ℝ}
    (d0 : 0 < W.deg y) (d1 : W.deg y < 1) (hi : f.hi = true → 1 / 2 ≤ W.deg y) (lo : f.hi = false → W.deg y ≤ 1 / 2)
    (he : ee W.G (W.nbh y) = W.deg y ^ 2 * z) (hE : eZ W y ≤ f.Es (W.deg y) z S) (hD : Ds (W.deg y) z S ≤ mis W y (W.nbh y))
    (hDm : mis W y (W.nbh y) ≤ Ds (W.deg y) z S + f.dm) :
    Pt f (W.deg y) z S := by
  have hh : 0 < 1 - W.deg y := by linarith
  have E0 := eZ_nonneg W y
  have D0 := mis_nonneg W y (W.nbh_nonneg y)
  have e4 := W.e_nbh_le y
  set d := W.deg y
  set Dt := mis W y (W.nbh y)
  set Et := eZ W y
  refine ⟨d0, d1, hi, lo, E0.trans hE, D0.trans hDm, fun h => ?_, fun h h1 => ?_⟩
  · -- `N(y)/(2d)` against the rest
    have hd := hi h
    have a0 : 0 ≤ 1 / (2 * d) := by positivity
    have a1 : 1 / (2 * d) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have ad : 1 / (2 * d) * d = 1 / 2 := by field_simp
    have key := split1 hF y a0 a1 le_rfl zero_le_one (by rw [zero_mul, add_zero]; exact ad)
    have small : (1 / (2 * d)) ^ 2 * ee W.G (W.nbh y) ≤ 1 / 16 := by
      have h1 := mul_le_mul_of_nonneg_left e4 (sq_nonneg (1 / (2 * d)))
      have h2 : (1 / (2 * d)) ^ 2 * (d ^ 2 / 4) = (1 / (2 * d) * d) ^ 2 / 4 := by ring
      rw [h2, ad] at h1; linarith
    rcases lt_max_iff.mp key with h1 | h1
    · linarith
    · rw [he] at h1
      set α := 1 / (2 * d) with hα
      have h2 := mul_lt_mul_of_pos_left h1 d0
      have b1 : d * ((1 - α) ^ 2 * (d ^ 2 * z)) = (d - 1 / 2) ^ 2 * (d * z) := by rw [← ad]; ring
      have b2 : d * ((1 - 0) * ((1 - α) * (d * (1 - d) - Dt))) = (d - 1 / 2) * (d * (1 - d) - Dt) := by rw [← ad]; ring
      have b3 : d * ((1 - α) ^ 2 * (d ^ 2 * z) + (1 - 0) * ((1 - α) * (d * (1 - d) - Dt)) + (1 - 0) ^ 2 * Et)
          = (d - 1 / 2) ^ 2 * (d * z) + (d - 1 / 2) * (d * (1 - d) - Dt) + d * Et := by rw [← b1, ← b2]; ring
      rw [b3] at h2
      have c1 := mul_le_mul_of_nonneg_left hE d0.le
      have c2 := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ d - 1 / 2)
      unfold Fam.Es at c1
      unfold Ds at c2
      linarith
  · -- `N(y) + g Z` against `Z / (2 h)`
    have hd := lo h
    set g := (1 / 2 - d) / (1 - d) with hg
    have gh : g * (1 - d) = 1 / 2 - d := div_mul_cancel₀ _ hh.ne'
    have g0 : 0 ≤ g := div_nonneg (by linarith) hh.le
    have g1 : g ≤ 1 := (div_le_one hh).mpr (by linarith)
    have key := split1 hF y zero_le_one le_rfl g0 g1 (by rw [gh]; ring)
    have hsq : (0 : ℝ) < (1 - d) ^ 2 := by positivity
    rcases lt_max_iff.mp key with h2 | h2
    · rw [he] at h2
      have h3 := mul_lt_mul_of_pos_left h2 hsq
      have b : (1 - d) ^ 2 * (1 ^ 2 * (d ^ 2 * z) + g * (1 * (d * (1 - d) - Dt)) + g ^ 2 * Et)
          = (1 - d) ^ 2 * (d ^ 2 * z) + (g * (1 - d)) * (1 - d) * (d * (1 - d) - Dt) + (g * (1 - d)) ^ 2 * Et := by ring
      rw [b, gh] at h3
      have c1 := mul_le_mul_of_nonneg_left hE (sq_nonneg (1 / 2 - d))
      have c2 := mul_le_mul_of_nonneg_left hD (mul_nonneg (by linarith : 0 ≤ 1 / 2 - d) hh.le)
      linarith
    · exfalso
      have h3 := mul_lt_mul_of_pos_left h2 hsq
      have b : (1 - d) ^ 2 * ((1 - 1) ^ 2 * ee W.G (W.nbh y) + (1 - g) * ((1 - 1) * (d * (1 - d) - Dt)) + (1 - g) ^ 2 * Et)
          = ((1 - d) - g * (1 - d)) ^ 2 * Et := by ring
      rw [b, gh] at h3
      linarith

/-- `κ` for Theorem B#: every `K` within both edge bounds is at most the smaller of the two. -/
theorem kappa {d e z K : ℝ} (d0 : 0 < d) (he : e = d ^ 2 * z) (h1 : d ^ 2 * K ≤ 2 * e * d ^ 2 - 8 * e ^ 2)
    (h2 : d ^ 4 * K ≤ e * d ^ 4 - 8 * e ^ 3) : K ≤ min (d ^ 2 * kz false z) (d ^ 2 * kz true z) := by
  rw [he] at h1 h2
  refine le_min (le_of_mul_le_mul_left ?_ (by positivity : 0 < d ^ 2)) (le_of_mul_le_mul_left ?_ (by positivity : 0 < d ^ 4))
  · unfold kz; linarith
  · unfold kz; linarith

/-- **Theorem B#, checked.** A vertex of the box above the cap contradicts failure. -/
theorem checkB_false {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (y : Fin k) {f : Fam} {dl dh zl zh : Int} {a b : Tr}
    (h : checkB f dl dh zl zh a b = true) {z S : ℝ} (P : Pt f (W.deg y) z S) (he : ee W.G (W.nbh y) = W.deg y ^ 2 * z)
    (hE : eZ W y ≤ f.Es (W.deg y) z S) (hD : Ds (W.deg y) z S ≤ mis W y (W.nbh y))
    (hd : In1 dl dh (W.deg y)) (hz : In1 zl zh z) (hS : f.cap (W.deg y) (W.deg y ^ 2 * z) ≤ S) : False := by
  have hcl := checkB_closed h (κ := min (W.deg y ^ 2 * kz false z) (W.deg y ^ 2 * kz true z)) P
    (fun w => by cases w; exacts [min_le_left _ _, min_le_right _ _]) hd hz hS
  rw [← he] at hcl
  refine bsharp hF y P.d0 P.d1 (E := f.Es (W.deg y) z S) (D := Ds (W.deg y) z S) (l := 0) ?_ ?_
    (fun K h1 h2 => kappa P.d0 he h1 h2) le_rfl (by linarith [P.d0]) (Or.inl rfl) hcl
  · rw [← eZ_eq]; exact hE
  · rw [← mis_nbh]; exact hD

end Cap
end DenseHalfK4Free
