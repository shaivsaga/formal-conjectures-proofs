module

public import BSharpCap.CapTypes
public import DenseHalfK4Free.LowCheck

/-!
# One vertex above a cap of Theorem L

`Good m1 hi p`: the piece `p` of a cap table has an accepted certificate at density `m1`. Then no failing graph of density at most
`m1` has a vertex on `p` with `S` above the cap.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace Cap

open WeightedK4Free

variable {k : ℕ}

/-- The integer family `f` on `[dl, dh]` is the cap `S ≤ d μ(d)` of the piece `p`. -/
def fits (m1 : ℚ) (hi : Bool) (p : Low.Piece) (f : Fam) (dl dh : Int) : Bool :=
  f.hi == hi && decide (f.A = 0) && decide (f.F = 0) && decide (f.dM = 0) && decide (2 * (f.hM : ℚ) = 16 * f.n * m1) &&
  decide ((f.C : ℚ) = 16 * f.n * p.s) && decide ((f.B : ℚ) = 16 * f.n * (p.u0 - p.s * p.d0)) &&
  decide ((dl : ℚ) ≤ 1048576 * p.d0) && decide (1048576 * p.d1 ≤ (dh : ℚ)) &&
  decide (0 < p.d0) && (if hi then decide (1 / 2 ≤ p.d0) else decide (p.d1 ≤ 1 / 2))

def Good (m1 : ℚ) (hi : Bool) (p : Low.Piece) : Prop :=
  ∃ f dl dh, (∃ a b, checkB f dl dh 0 262144 a b = true) ∧ fits m1 hi p f dl dh = true

theorem good_nil {m1 : ℚ} {hi : Bool} : ∀ p ∈ ([] : List Low.Piece), Good m1 hi p := fun p h => by simp at h
theorem good_cons {m1 : ℚ} {hi : Bool} {q : Low.Piece} {l : List Low.Piece} (h : Good m1 hi q) (hl : ∀ p ∈ l, Good m1 hi p) :
    ∀ p ∈ q :: l, Good m1 hi p := fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ h) (hl p)

/-- A vertex adjacent to everything contradicts failure. -/
theorem deg_lt_one {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (y : Fin k) : W.deg y < 1 := by
  refine lt_of_le_of_ne (W.deg_le_one y) fun h => ?_
  have hr : ∀ u, rst W y u = 0 := fun u => by
    have h0 : ∑ u, rst W y u = 0 := by rw [rst_mass, h]; ring
    exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => rst_nonneg W y u).mp h0 u (Finset.mem_univ u)
  have hZ : eZ W y = 0 := by
    unfold eZ; exact ee_zero W.G fun u v hu _ _ => hu (hr u)
  have key := split1 hF y (α := 1 / 2) (p := 1) (by norm_num) (by norm_num) (by norm_num) le_rfl (by rw [h]; norm_num)
  have e4 := W.e_nbh_le y
  have m0 := mis_nonneg W y (W.nbh_nonneg y)
  rw [hZ, h] at key
  rw [h] at e4
  rcases lt_max_iff.mp key with h1 | h1 <;> linarith

/-- **One vertex above the cap of a certified piece excludes failure.** -/
theorem good_false {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) {m1 : ℚ} (hm : W.density ≤ m1) (y : Fin k) {hi : Bool}
    {p : Low.Piece} (hp : Good m1 hi p) (hno : ¬ p.Holds W y) : False := by
  obtain ⟨f, dl, dh, ⟨a, b, hc⟩, hfit⟩ := hp
  unfold fits at hfit
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhi, hA⟩, hFz⟩, hdM⟩, hM⟩, hC⟩, hB⟩, hdl⟩, hdh⟩, hd0⟩, hside⟩ := hfit
  unfold Low.Piece.Holds at hno
  push Not at hno
  obtain ⟨h0, h1, hS⟩ := hno
  have hf : f.Ok := by
    unfold checkB at hc; simp only [Bool.and_eq_true] at hc; exact Fam.ok_sound hc.1.1
  have n0 := hf.n0
  have hd0' : (0 : ℝ) < p.d0 := by exact_mod_cast hd0
  have d0 : 0 < W.deg y := hd0'.trans_le h0
  have d1 := deg_lt_one hF y
  have hsq : 0 < W.deg y ^ 2 := by positivity
  obtain ⟨z, hz⟩ : ∃ z, ee W.G (W.nbh y) = W.deg y ^ 2 * z := ⟨ee W.G (W.nbh y) / W.deg y ^ 2, (mul_div_cancel₀ _ hsq.ne').symm⟩
  have z0 : 0 ≤ z := by
    have := ee_nonneg W.G (W.nbh_nonneg y); rw [hz] at this; exact nonneg_of_mul_nonneg_right this hsq
  have z1 : z ≤ 1 / 4 := by
    have := W.e_nbh_le y; rw [hz] at this
    exact le_of_mul_le_mul_left (by linarith) hsq
  have hM' : f.hm = m1 / 2 := by
    have : (2 : ℝ) * f.hM = 16 * f.n * m1 := by exact_mod_cast hM
    unfold Fam.hm; rw [div_eq_iff (by positivity)]; linarith
  have hdm : f.dm = 0 := by unfold Fam.dm; rw [hdM]; simp
  have hcap : f.cap (W.deg y) (W.deg y ^ 2 * z) = W.deg y * p.mu (W.deg y) := by
    have c1 : (f.C : ℝ) = 16 * f.n * p.s := by exact_mod_cast hC
    have c2 : (f.B : ℝ) = 16 * f.n * (p.u0 - p.s * p.d0) := by exact_mod_cast hB
    unfold Fam.cap Low.Piece.mu
    rw [div_eq_iff (by positivity), hA, hFz, c1, c2]; push_cast; ring
  have hE : eZ W y ≤ f.Es (W.deg y) z (W.S y) := by
    rw [eZ_eq, hz]; unfold Fam.Es; rw [hM']; linarith
  have hD : Ds (W.deg y) z (W.S y) = mis W y (W.nbh y) := by rw [mis_nbh, hz]; rfl
  have b0 : (dl : ℝ) ≤ 1048576 * p.d0 := by exact_mod_cast hdl
  have b1 : 1048576 * (p.d1 : ℝ) ≤ dh := by exact_mod_cast hdh
  have P : Pt f (W.deg y) z (W.S y) := by
    refine pt_of_vertex hF y d0 d1 (fun h => ?_) (fun h => ?_) hz hE hD.le (by rw [hdm, hD, add_zero])
    · rw [← hhi, h] at hside
      have h2 : (1 : ℚ) / 2 ≤ p.d0 := by simpa using hside
      have : ((1 / 2 : ℚ) : ℝ) ≤ p.d0 := by exact_mod_cast h2
      push_cast at this; linarith
    · rw [← hhi, h] at hside
      have h2 : p.d1 ≤ (1 : ℚ) / 2 := by simpa using hside
      have : (p.d1 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h2
      push_cast at this; linarith
  exact checkB_false hF y hc P hz hE hD.le ⟨by linarith, by linarith⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
    (by rw [hcap]; exact hS.le)

end Cap
end DenseHalfK4Free
