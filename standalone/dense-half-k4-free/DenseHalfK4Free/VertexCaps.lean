module

public import DenseHalfK4Free.Core

/-!
# Vertex caps and one-vertex rows (`opus_O2_statement_S.md`, sections 1-2)

`d = a + b` splits the degree of `y` over `L = {d < 1/2}` and `H`; `S y` is the sum of degrees over `N(y)`.
The caps on `S` come from real splits of the failing graph, the rows from double counting and weighted Mantel.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace WeightedK4Free

variable {k : ℕ} (W : WeightedK4Free k)

/-- The neighbourhood of `y` as a profile. -/
noncomputable def nbh (y u : Fin k) : ℝ := if W.G.Adj y u then W.w u else 0
/-- Sum of degrees over `N(y)`. -/
noncomputable def S (y : Fin k) : ℝ := nb W.G (fun u => W.w u * W.deg u) y
/-- The low part `L` as a profile. -/
noncomputable def lo (v : Fin k) : ℝ := if W.deg v < 1 / 2 then W.w v else 0
/-- The high part `H` as a profile. -/
noncomputable def hi (v : Fin k) : ℝ := if W.deg v < 1 / 2 then 0 else W.w v
/-- Degree of `y` into `L`. -/
noncomputable def a (y : Fin k) : ℝ := nb W.G W.lo y
/-- Degree of `y` into `H`. -/
noncomputable def b (y : Fin k) : ℝ := nb W.G W.hi y

theorem nbh_nonneg (y u : Fin k) : 0 ≤ W.nbh y u := by
  unfold nbh; split_ifs; exacts [W.w_nonneg u, le_rfl]
theorem nbh_le (y u : Fin k) : W.nbh y u ≤ W.w u := by
  unfold nbh; split_ifs; exacts [le_rfl, W.w_nonneg u]
theorem lo_nonneg (v : Fin k) : 0 ≤ W.lo v := by
  unfold lo; split_ifs; exacts [W.w_nonneg v, le_rfl]
theorem hi_nonneg (v : Fin k) : 0 ≤ W.hi v := by
  unfold hi; split_ifs; exacts [le_rfl, W.w_nonneg v]
theorem lo_add_hi (v : Fin k) : W.lo v + W.hi v = W.w v := by
  unfold lo hi; split_ifs <;> simp
theorem deg_eq_add (y : Fin k) : W.deg y = W.a y + W.b y := by
  unfold a b; rw [← nb_add, W.deg_eq]; congr 1; funext v; exact (W.lo_add_hi v).symm
theorem a_nonneg (y : Fin k) : 0 ≤ W.a y := nb_nonneg _ W.lo_nonneg y
theorem b_nonneg (y : Fin k) : 0 ≤ W.b y := nb_nonneg _ W.hi_nonneg y
theorem lam_eq : W.lam = ∑ v, W.lo v := rfl
theorem sum_hi : ∑ v, W.hi v = 1 - W.lam := by
  have h : ∑ v, (W.lo v + W.hi v) = 1 := by simp only [lo_add_hi]; exact W.w_sum
  rw [Finset.sum_add_distrib] at h; rw [lam_eq]; linarith
theorem a_le_lam (y : Fin k) : W.a y ≤ W.lam := nb_le_mass _ W.lo_nonneg y
theorem b_le (y : Fin k) : W.b y ≤ 1 - W.lam := (nb_le_mass _ W.hi_nonneg y).trans_eq W.sum_hi
theorem lam_nonneg : 0 ≤ W.lam := Finset.sum_nonneg fun v _ => W.lo_nonneg v
theorem lam_le_one : W.lam ≤ 1 := by
  have : 0 ≤ ∑ v, W.hi v := Finset.sum_nonneg fun v _ => W.hi_nonneg v
  rw [sum_hi] at this; linarith

theorem nbh_mass (y : Fin k) : ∑ u, W.nbh y u = W.deg y := rfl

theorem sum_nbh_mul (y : Fin k) (f : Fin k → ℝ) :
    ∑ u, W.nbh y u * f u = nb W.G (fun u => W.w u * f u) y := by
  unfold nbh nb; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp

theorem S_eq (y : Fin k) : W.S y = ∑ u, W.nbh y u * nb W.G W.w u := (W.sum_nbh_mul y _).symm

/-- Mantel in the neighbourhood. -/
theorem e_nbh_le (y : Fin k) : ee W.G (W.nbh y) ≤ W.deg y ^ 2 / 4 := by
  refine mantel W.G (W.nbh_nonneg y) (W.triFree_nbhd y fun u hu => ?_)
  by_contra h; exact hu (by simp [nbh, h])

theorem density_half : ee W.G W.w = W.density / 2 := by rw [density_eq]; ring

/-- `S = 2 e(N(y)) + e(N(y), rest)`, and the cross part is at most `d (1 - d)`. -/
theorem S_sub_le (y : Fin k) : W.S y - 2 * ee W.G (W.nbh y) ≤ W.deg y * (1 - W.deg y) := by
  have h : W.S y - 2 * ee W.G (W.nbh y) = ∑ u, W.nbh y u * nb W.G (fun u => W.w u - W.nbh y u) u := by
    simp only [nb_sub, mul_sub, Finset.sum_sub_distrib]
    rw [S_eq]; unfold ee; ring
  rw [h]
  calc _ ≤ ∑ u, W.nbh y u * (1 - W.deg y) := by
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (W.nbh_nonneg y u)
        refine (nb_le_mass W.G (fun v => sub_nonneg.mpr (W.nbh_le y v)) u).trans_eq ?_
        rw [Finset.sum_sub_distrib, W.w_sum, nbh_mass]
    _ = _ := by rw [← Finset.sum_mul, nbh_mass]

/-- Cap 1, from `D ≥ 0`. -/
theorem cap1 (y : Fin k) : W.S y ≤ W.deg y - W.deg y ^ 2 / 2 := by
  have := W.S_sub_le y; have := W.e_nbh_le y; linarith

/-- Edge mass outside `N(y)`. -/
theorem e_rest (y : Fin k) :
    ee W.G (fun u => W.w u - W.nbh y u) = W.density / 2 + ee W.G (W.nbh y) - W.S y := by
  rw [ee_sub, density_half, S_eq]

/-- Cap 2, from `E ≥ 0`. -/
theorem cap2 (y : Fin k) : W.S y ≤ W.density / 2 + W.deg y ^ 2 / 4 := by
  have h := ee_nonneg W.G (fun u => sub_nonneg.mpr (W.nbh_le y u))
  rw [e_rest] at h
  have := W.e_nbh_le y; linarith

theorem c_val : (cExt : ℝ) = 425 / 6498 := by norm_num [cExt]

/-- Cap 3 on `H`: the split `1_{N(y)} / (2d)` must fail on the outside. -/
theorem cap3 {M : ℝ} (hF : W.FailsAt M) (hM : (cExt : ℝ) < M) {y : Fin k} (hd : 1 / 2 ≤ W.deg y) :
    W.S y ≤ W.deg y * (W.density - 151 / 25992) := by
  have hd0 : 0 < W.deg y := by linarith
  set d := W.deg y with hddef
  have ht0 : 0 < 1 / (2 * d) := by positivity
  have ht1 : 1 / (2 * d) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h := hF.profile (x := fun u => 1 / (2 * d) * W.nbh y u)
    (fun u => mul_nonneg ht0.le (W.nbh_nonneg y u))
    (fun u => (mul_le_of_le_one_left (W.nbh_nonneg y u) ht1).trans (W.nbh_le y u))
    (by rw [← Finset.mul_sum, nbh_mass, ← hddef]; field_simp)
  have hx : ∑ u, 1 / (2 * d) * W.nbh y u * nb W.G W.w u = 1 / (2 * d) * W.S y := by
    rw [S_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  rw [ee_sub, ee_smul, density_half, hx] at h
  have he : (1 / (2 * d)) ^ 2 * ee W.G (W.nbh y) ≤ 1 / 16 := by
    have := mul_le_mul_of_nonneg_left (W.e_nbh_le y) (sq_nonneg (1 / (2 * d)))
    refine this.trans_eq ?_
    rw [← hddef]; field_simp; norm_num
  rw [c_val] at hM
  have h1 : M ≤ W.density / 2 + (1 / (2 * d)) ^ 2 * ee W.G (W.nbh y) - 1 / (2 * d) * W.S y := by
    rcases le_max_iff.mp h with h | h
    · linarith
    · exact h
  have h2 : 1 / (2 * d) * W.S y ≤ W.density / 2 + 1 / 16 - 425 / 6498 := by linarith
  have h3 : W.S y = 2 * d * (1 / (2 * d) * W.S y) := by field_simp
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * d)
  linarith

/-- Any profile spans at most half the square of its mass. -/
theorem ee_le_sq {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) : ee W.G x ≤ (∑ u, x u) ^ 2 / 2 := by
  unfold ee
  have : ∑ v, x v * nb W.G x v ≤ ∑ v, x v * ∑ u, x u :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (nb_le_mass W.G hx v) (hx v)
  rw [← Finset.sum_mul] at this
  linarith

/-- Cap 4 on `L` close to `1/2`: the split `1` on `N(y)`, `g = (1/2-d)/(1-d)` elsewhere must fail on the outside. -/
theorem cap4 {M : ℝ} (hF : W.FailsAt M) (hM : (cExt : ℝ) < M) {y : Fin k}
    (hd : 49 / 100 ≤ W.deg y) (hd1 : W.deg y < 1 / 2) :
    W.S y ≤ W.density / 2 + W.deg y ^ 2 / 4 - 850 / 3249 * (1 - W.deg y) ^ 2 := by
  set d := W.deg y with hddef
  have hh : 0 < 1 - d := by linarith
  set g := (1 / 2 - d) / (1 - d) with hg
  have hg0 : 0 ≤ g := div_nonneg (by linarith) hh.le
  have hgh : g * (1 - d) = 1 / 2 - d := by rw [hg]; field_simp
  have hg1 : g ≤ 1 := by rw [hg, div_le_one hh]; linarith
  let r : Fin k → ℝ := fun u => W.w u - W.nbh y u
  have hr0 : ∀ u, 0 ≤ r u := fun u => sub_nonneg.mpr (W.nbh_le y u)
  have hrm : ∑ u, r u = 1 - d := by
    simp only [r]; rw [Finset.sum_sub_distrib, W.w_sum, nbh_mass]
  have h := hF.profile (x := fun u => W.nbh y u + g * r u)
    (fun u => add_nonneg (W.nbh_nonneg y u) (mul_nonneg hg0 (hr0 u)))
    (fun u => by have := mul_le_of_le_one_left (hr0 u) hg1; simp only [r] at this ⊢; linarith)
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrm, nbh_mass, hgh]; ring)
  have e1 : (fun u => W.w u - (W.nbh y u + g * r u)) = fun u => (1 - g) * r u := by
    funext u; simp only [r]; ring
  have hcr : ∑ u, W.nbh y u * nb W.G (fun u => g * r u) u ≤ g * (d * (1 - d)) := by
    have h1 : ∑ u, W.nbh y u * nb W.G (fun u => g * r u) u = g * (W.S y - 2 * ee W.G (W.nbh y)) := by
      have : W.S y - 2 * ee W.G (W.nbh y) = ∑ u, W.nbh y u * nb W.G r u := by
        simp only [r, nb_sub, mul_sub, Finset.sum_sub_distrib]
        rw [S_eq]; unfold ee; ring
      rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [nb_smul]; ring
    rw [h1]; exact mul_le_mul_of_nonneg_left (W.S_sub_le y) hg0
  have hE := W.ee_le_sq hr0
  rw [hrm] at hE
  have hin : ee W.G (fun u => W.nbh y u + g * r u) ≤ 1 / 8 - d ^ 2 / 4 := by
    rw [ee_add W.G (W.nbh y) (fun u => g * r u), ee_smul]
    have h1 := W.e_nbh_le y
    have h2 := mul_le_mul_of_nonneg_left hE (sq_nonneg g)
    have h3 : g ^ 2 * ((1 - d) ^ 2 / 2) = (1 / 2 - d) ^ 2 / 2 := by rw [← hgh]; ring
    have h4 : g * (d * (1 - d)) = (1 / 2 - d) * d := by rw [← hgh]; ring
    rw [← hddef] at h1
    nlinarith
  rw [c_val] at hM
  rw [e1, ee_smul] at h
  have hlow : (1 : ℝ) / 8 - d ^ 2 / 4 < 425 / 6498 := by nlinarith
  have h1 : M ≤ (1 - g) ^ 2 * ee W.G r := by
    rcases le_max_iff.mp h with h | h
    · linarith
    · exact h
  have h2 : (1 - d) ^ 2 * ((1 - g) ^ 2 * ee W.G r) = 1 / 4 * ee W.G r := by
    have : (1 - g) * (1 - d) = 1 / 2 := by linarith
    calc _ = ((1 - g) * (1 - d)) ^ 2 * ee W.G r := by ring
      _ = _ := by rw [this]; norm_num
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - d))
  have h4 := mul_le_mul_of_nonneg_left hM.le (sq_nonneg (1 - d))
  have h5 : ee W.G r = W.density / 2 + ee W.G (W.nbh y) - W.S y := W.e_rest y
  have h6 := W.e_nbh_le y
  rw [h2, h5] at h3
  linarith

/-! ### The rows -/

theorem sum_S (z : Fin k → ℝ) : ∑ v, z v * W.S v = ∑ v, W.w v * W.deg v * nb W.G z v := by
  unfold S; exact pair_comm W.G z _

/-- Edges of `H` meeting `N(y) ∩ H`: `Σ_{x ∈ N(y) ∩ H} b(x) ≤ e(H)·… `, the source of R8 and R9. -/
theorem row_pt (y : Fin k) :
    nb W.G (fun u => W.hi u * W.b u) y ≤ 1 / 2 * ∑ v, W.hi v * W.b v + W.b y ^ 2 / 4 := by
  let n : Fin k → ℝ := fun u => if W.G.Adj y u then W.hi u else 0
  have hn0 : ∀ u, 0 ≤ n u := fun u => by simp only [n]; split_ifs; exacts [W.hi_nonneg u, le_rfl]
  have hn1 : ∀ u, n u ≤ W.hi u := fun u => by simp only [n]; split_ifs; exacts [le_rfl, W.hi_nonneg u]
  have hm : ee W.G n ≤ W.b y ^ 2 / 4 := by
    refine mantel W.G hn0 (W.triFree_nbhd y fun u hu => ?_)
    by_contra h; exact hu (by simp [n, h])
  have h := ee_nonneg W.G (fun u => sub_nonneg.mpr (hn1 u))
  rw [ee_sub] at h
  have h1 : ∑ v, n v * nb W.G W.hi v = nb W.G (fun u => W.hi u * W.b u) y := by
    simp only [n, nb, b]; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  have h2 : ee W.G W.hi = 1 / 2 * ∑ v, W.hi v * W.b v := rfl
  rw [h1, h2] at h
  linarith

/-- R8: `Σ_H b (a - λ/2) ≤ Σ_L b²/4`. -/
theorem row8 : ∑ v, W.hi v * (W.b v * (W.a v - W.lam / 2)) ≤ ∑ v, W.lo v * (W.b v ^ 2 / 4) := by
  have h : ∑ y, W.lo y * nb W.G (fun u => W.hi u * W.b u) y
      ≤ ∑ y, W.lo y * (1 / 2 * ∑ v, W.hi v * W.b v + W.b y ^ 2 / 4) :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (W.row_pt y) (W.lo_nonneg y)
  rw [pair_comm] at h
  simp only [mul_add, Finset.sum_add_distrib] at h
  rw [← Finset.sum_mul, ← lam_eq] at h
  have e : ∑ v, W.hi v * (W.b v * (W.a v - W.lam / 2))
      = ∑ v, W.hi v * W.b v * nb W.G W.lo v - W.lam * (1 / 2 * ∑ v, W.hi v * W.b v) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by unfold a; ring
  rw [e]; linarith

/-- R9: `Σ_H b (3b/4 - η/2) ≤ 0`. -/
theorem row9 : ∑ v, W.hi v * (W.b v * (3 / 4 * W.b v - (1 - W.lam) / 2)) ≤ 0 := by
  have h : ∑ y, W.hi y * nb W.G (fun u => W.hi u * W.b u) y
      ≤ ∑ y, W.hi y * (1 / 2 * ∑ v, W.hi v * W.b v + W.b y ^ 2 / 4) :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (W.row_pt y) (W.hi_nonneg y)
  rw [pair_comm] at h
  simp only [mul_add, Finset.sum_add_distrib] at h
  rw [← Finset.sum_mul, sum_hi] at h
  have e : ∑ v, W.hi v * (W.b v * (3 / 4 * W.b v - (1 - W.lam) / 2))
      = ∑ v, W.hi v * W.b v * nb W.G W.hi v - ∑ v, W.hi v * (W.b v ^ 2 / 4)
        - (1 - W.lam) * (1 / 2 * ∑ v, W.hi v * W.b v) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by change _ = _ * W.b v - _ - _; ring
  rw [e]; linarith

/-- Dual polynomial on `L`. -/
noncomputable def thetaL (y3 al be ga : ℝ) (v : Fin k) : ℝ :=
  (W.deg v - W.density) - y3 * W.b v - al * (W.b v * W.deg v) - be * (W.a v * W.deg v - W.S v)
    + ga * (W.b v ^ 2 / 4)
/-- Dual polynomial on `H`. -/
noncomputable def thetaH (y3 al be ga ka : ℝ) (v : Fin k) : ℝ :=
  (W.deg v - W.density) + y3 * W.a v - al * (W.b v * W.deg v - W.S v) - be * (W.a v * W.deg v)
    - ga * (W.b v * (W.a v - W.lam / 2)) - ka * (W.b v * (3 / 4 * W.b v - (1 - W.lam) / 2))

/-- Weak duality: the weighted sum of the dual polynomial is nonnegative on every weighted K4-free graph. -/
theorem theta_sum_nonneg (y3 al be ga ka : ℝ) (hga : 0 ≤ ga) (hka : 0 ≤ ka) :
    0 ≤ ∑ v, W.lo v * W.thetaL y3 al be ga v + ∑ v, W.hi v * W.thetaH y3 al be ga ka v := by
  have hdens : ∑ v, W.w v * (W.deg v - W.density) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, W.w_sum]
    unfold density; ring
  have h2 : ∑ v, W.hi v * W.a v = ∑ v, W.lo v * W.b v := pair_comm W.G _ _
  have h3 : ∑ v, W.hi v * W.S v = ∑ v, W.w v * W.deg v * W.b v := W.sum_S _
  have h4 : ∑ v, W.lo v * W.S v = ∑ v, W.w v * W.deg v * W.a v := W.sum_S _
  have h8 := mul_le_mul_of_nonneg_left W.row8 hga
  have h9 := mul_le_mul_of_nonneg_left W.row9 hka
  have e : ∑ v, W.lo v * W.thetaL y3 al be ga v + ∑ v, W.hi v * W.thetaH y3 al be ga ka v
      = ∑ v, W.w v * (W.deg v - W.density)
        + y3 * (∑ v, W.hi v * W.a v - ∑ v, W.lo v * W.b v)
        + al * (∑ v, W.hi v * W.S v - ∑ v, W.w v * W.deg v * W.b v)
        + be * (∑ v, W.lo v * W.S v - ∑ v, W.w v * W.deg v * W.a v)
        + (ga * ∑ v, W.lo v * (W.b v ^ 2 / 4) - ga * ∑ v, W.hi v * (W.b v * (W.a v - W.lam / 2)))
        - ka * ∑ v, W.hi v * (W.b v * (3 / 4 * W.b v - (1 - W.lam) / 2)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← W.lo_add_hi v]; unfold thetaL thetaH; ring
  rw [e, hdens, h2, h3, h4]
  linarith

/-- If the dual polynomial is `≤ -y0` on `L`, `≤ -y1` on `H` and `y0 λ + y1 (1-λ) > 0`, there is no such graph. -/
theorem dual_contradiction (y0 y1 y3 al be ga ka : ℝ) (hga : 0 ≤ ga) (hka : 0 ≤ ka)
    (hL : ∀ v, 0 < W.w v → W.deg v < 1 / 2 → W.thetaL y3 al be ga v ≤ -y0)
    (hH : ∀ v, 0 < W.w v → 1 / 2 ≤ W.deg v → W.thetaH y3 al be ga ka v ≤ -y1)
    (hy : 0 < y0 * W.lam + y1 * (1 - W.lam)) : False := by
  have h := W.theta_sum_nonneg y3 al be ga ka hga hka
  have h1 : ∑ v, W.lo v * W.thetaL y3 al be ga v ≤ ∑ v, W.lo v * -y0 := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold lo; split_ifs with hd
    · rcases (W.w_nonneg v).eq_or_lt with hw | hw
      · simp [← hw]
      · exact mul_le_mul_of_nonneg_left (hL v hw hd) hw.le
    · simp
  have h2 : ∑ v, W.hi v * W.thetaH y3 al be ga ka v ≤ ∑ v, W.hi v * -y1 := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold hi; split_ifs with hd
    · simp
    · rcases (W.w_nonneg v).eq_or_lt with hw | hw
      · simp [← hw]
      · exact mul_le_mul_of_nonneg_left (hH v hw (not_lt.mp hd)) hw.le
  rw [← Finset.sum_mul, ← lam_eq] at h1
  rw [← Finset.sum_mul, sum_hi] at h2
  linarith

/-- Weighted Turan bound `m ≤ 2/3`, from cap 1 and Cauchy-Schwarz. -/
theorem density_le_turan : W.density ≤ 2 / 3 := by
  have h1 : ∑ v, W.w v * W.S v = ∑ v, W.w v * W.deg v ^ 2 := by
    rw [sum_S]; exact Finset.sum_congr rfl fun v _ => by rw [← W.deg_eq]; ring
  have h2 : ∑ v, W.w v * W.S v ≤ ∑ v, W.w v * (W.deg v - W.deg v ^ 2 / 2) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (W.cap1 v) (W.w_nonneg v)
  have h3 : ∑ v, W.w v * (W.deg v - W.deg v ^ 2 / 2) = W.density - 1 / 2 * ∑ v, W.w v * W.deg v ^ 2 := by
    unfold density; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h4 := cauchy W.w_nonneg W.deg
  rw [W.w_sum, one_mul] at h4
  change W.density ^ 2 ≤ _ at h4
  rw [h1, h3] at h2
  by_contra hlt
  push Not at hlt
  nlinarith

end WeightedK4Free
end DenseHalfK4Free
