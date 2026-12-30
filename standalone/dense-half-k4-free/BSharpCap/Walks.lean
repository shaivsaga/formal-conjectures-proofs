module

public import DenseHalfK4Free.VertexCaps

/-! # Weighted edge calculus: three-part profiles, walks with three edges, four-cycles -/

@[expose] public section

namespace DenseHalfK4Free
namespace Cap

section Vector

variable {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]

/-- Edge mass between two profiles. -/
noncomputable def cr (x y : Fin k → ℝ) : ℝ := ∑ v, x v * nb G y v

/-- `α A + β R + γ B`. -/
def comb (A R B : Fin k → ℝ) (α β γ : ℝ) (u : Fin k) : ℝ := α * A u + β * R u + γ * B u

theorem cr_comm (x y : Fin k → ℝ) : cr G x y = cr G y x := pair_comm G x y

theorem cr_nonneg {x y : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hy : ∀ u, 0 ≤ y u) : 0 ≤ cr G x y :=
  Finset.sum_nonneg fun v _ => mul_nonneg (hx v) (nb_nonneg G hy v)

theorem cr_comb (A R B y : Fin k → ℝ) (α β γ : ℝ) :
    cr G (comb A R B α β γ) y = α * cr G A y + β * cr G R y + γ * cr G B y := by
  unfold cr comb
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem sum_comb (A R B : Fin k → ℝ) (α β γ : ℝ) :
    ∑ u, comb A R B α β γ u = α * ∑ u, A u + β * ∑ u, R u + γ * ∑ u, B u := by
  unfold comb
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]

theorem ee_self (x : Fin k → ℝ) : cr G x x = 2 * ee G x := by unfold cr ee; ring

theorem ee_comb (A R B : Fin k → ℝ) (α β γ : ℝ) :
    ee G (comb A R B α β γ) = α ^ 2 * ee G A + β ^ 2 * ee G R + γ ^ 2 * ee G B
      + α * β * cr G A R + α * γ * cr G A B + β * γ * cr G R B := by
  have h1 := cr_comb G A R B (comb A R B α β γ) α β γ
  rw [ee_self, cr_comm G A, cr_comm G R, cr_comm G B] at h1
  simp only [cr_comb, ee_self] at h1
  rw [cr_comm G R A, cr_comm G B A, cr_comm G B R] at h1
  linarith

theorem ee_zero {x : Fin k → ℝ} (h : ∀ u v, x u ≠ 0 → x v ≠ 0 → ¬ G.Adj u v) : ee G x = 0 := by
  unfold ee nb
  have : ∀ v, x v * ∑ u, (if G.Adj v u then x u else 0) = 0 := by
    intro v
    by_cases hv : x v = 0
    · simp [hv]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ => ?_)
      split_ifs with huv
      · by_contra hu; exact h v u hv hu huv
      · rfl
  simp [this]

/-- The part of the profile `x` next to `u`. -/
def loc (x : Fin k → ℝ) (u v : Fin k) : ℝ := if G.Adj u v then x v else 0

theorem loc_nonneg {x : Fin k → ℝ} (h : ∀ u, 0 ≤ x u) (u v : Fin k) : 0 ≤ loc G x u v := by
  unfold loc; split_ifs; exacts [h v, le_rfl]
theorem loc_le {x : Fin k → ℝ} (h : ∀ u, 0 ≤ x u) (u v : Fin k) : loc G x u v ≤ x v := by
  unfold loc; split_ifs; exacts [le_rfl, h v]
theorem loc_mass (x : Fin k → ℝ) (u : Fin k) : ∑ v, loc G x u v = nb G x u := rfl
theorem loc_adj {x : Fin k → ℝ} {u v : Fin k} (h : loc G x u v ≠ 0) : G.Adj u v ∧ x v ≠ 0 := by
  unfold loc at h; split_ifs at h with h1; exacts [⟨h1, h⟩, absurd rfl h]

theorem cr_loc (x y : Fin k → ℝ) (u : Fin k) : cr G (loc G x u) y = nb G (fun v => x v * nb G y v) u := by
  unfold cr loc; rw [nb]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

theorem cr_loc_mul (x f : Fin k → ℝ) (u : Fin k) : ∑ v, loc G x u v * f v = nb G (fun v => x v * f v) u := by
  unfold loc nb; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

/-- Three-factor AM-GM in the form used for walks. -/
theorem amgm3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 3 ≤ a * b + a⁻¹ + b⁻¹ := by
  have h : a * b + a⁻¹ + b⁻¹ - 3 = ((a * b) ^ 2 + a + b - 3 * (a * b)) / (a * b) := by field_simp; ring
  have h2 : 0 ≤ (a * b) ^ 2 + a + b - 3 * (a * b) := by
    obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ x ^ 2 = a := ⟨√a, Real.sqrt_nonneg a, Real.sq_sqrt ha.le⟩
    obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ y ^ 2 = b := ⟨√b, Real.sqrt_nonneg b, Real.sq_sqrt hb.le⟩
    have hs : 0 ≤ x * y := mul_nonneg hx hy
    have e : (x ^ 2 * y ^ 2) ^ 2 + x ^ 2 + y ^ 2 - 3 * (x ^ 2 * y ^ 2)
        = (x - y) ^ 2 + (x * y) * ((x * y - 1) ^ 2 * (x * y + 2)) := by ring
    rw [e]; positivity
  have := div_nonneg h2 (mul_pos ha hb).le
  linarith

/-- Blakley-Roy for walks with three edges: `(2e)³ ≤ t² Σ x_u x_v d_u d_v`. -/
theorem walk3 {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (he : 0 < ee G x) :
    (2 * ee G x) ^ 3 ≤ (∑ u, x u) ^ 2 * ∑ u, x u * nb G x u * nb G (fun v => x v * nb G x v) u := by
  set t := ∑ u, x u with ht
  set W := ∑ u, x u * nb G x u * nb G (fun v => x v * nb G x v) u with hW
  have h2e : ∑ v, x v * nb G x v = 2 * ee G x := by unfold ee; ring
  have hd0 := fun v => nb_nonneg G hx v
  have ht0 : 0 < t := by
    rcases (Finset.sum_nonneg fun v _ => hx v : 0 ≤ t).eq_or_lt with h | h
    · have : ∀ v, x v = 0 := fun v =>
        (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hx v).mp h.symm v (Finset.mem_univ v)
      simp [ee, this] at he
    · exact h
  set β := 2 * ee G x / t with hβ
  have hβ0 : 0 < β := by positivity
  -- pointwise AM-GM on the edges, then sum
  have key : ∑ u, ∑ v, (if G.Adj u v then x u * x v * 3 else 0)
      ≤ ∑ u, ∑ v, (if G.Adj u v then x u * x v * (nb G x u * nb G x v / β ^ 2 + β * (nb G x u)⁻¹
          + β * (nb G x v)⁻¹) else 0) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with huv
    · rcases (hx u).eq_or_lt with hu | hu
      · simp [← hu]
      rcases (hx v).eq_or_lt with hv | hv
      · simp [← hv]
      have hpos : ∀ {a b}, G.Adj a b → 0 < x b → 0 < nb G x a := fun {a b} hab hb =>
        lt_of_lt_of_le (by simpa [hab] using hb)
          (Finset.single_le_sum (f := fun c => if G.Adj a c then x c else 0)
            (fun c _ => by split_ifs; exacts [hx c, le_rfl]) (Finset.mem_univ b))
      have h1 := hpos huv hv
      have h2 := hpos huv.symm hu
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hu.le hv.le)
      refine (amgm3 (div_pos h1 hβ0) (div_pos h2 hβ0)).trans_eq ?_
      field_simp
    · exact le_rfl
  have hL : ∑ u, ∑ v, (if G.Adj u v then x u * x v * 3 else 0) = 3 * (2 * ee G x) := by
    rw [← h2e]; unfold nb; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hinv : ∀ u, x u * (nb G x u * (nb G x u)⁻¹) ≤ x u := fun u => by
    refine mul_le_of_le_one_right (hx u) ?_
    by_cases h : nb G x u = 0
    · simp [h]
    · rw [mul_inv_cancel₀ h]
  have hI : ∑ u, ∑ v, (if G.Adj u v then x u * x v * (β * (nb G x u)⁻¹) else 0) ≤ β * t := by
    rw [ht, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have : ∑ v, (if G.Adj u v then x u * x v * (β * (nb G x u)⁻¹) else 0)
        = β * (x u * (nb G x u * (nb G x u)⁻¹)) := by
      have e : β * (x u * (nb G x u * (nb G x u)⁻¹))
          = ∑ v, (β * x u * (nb G x u)⁻¹) * (if G.Adj u v then x v else 0) := by
        rw [← Finset.mul_sum]; change _ = _ * nb G x u; ring
      rw [e]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [this]; exact mul_le_mul_of_nonneg_left (hinv u) hβ0.le
  have hI' : ∑ u, ∑ v, (if G.Adj u v then x u * x v * (β * (nb G x v)⁻¹) else 0) ≤ β * t := by
    refine le_trans (le_of_eq ?_) hI
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj u v
    · simp only [h, h.symm, ite_true]; ring
    · have h' : ¬ G.Adj v u := fun q => h q.symm
      simp [h, h']
  have hM : ∑ u, ∑ v, (if G.Adj u v then x u * x v * (nb G x u * nb G x v / β ^ 2) else 0) = W / β ^ 2 := by
    rw [hW, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : nb G (fun v => x v * nb G x v) u = ∑ v, if G.Adj u v then x v * nb G x v else 0 := rfl
    rw [e, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  have hsplit : ∑ u, ∑ v, (if G.Adj u v then x u * x v * (nb G x u * nb G x v / β ^ 2 + β * (nb G x u)⁻¹
          + β * (nb G x v)⁻¹) else 0)
      = ∑ u, ∑ v, (if G.Adj u v then x u * x v * (nb G x u * nb G x v / β ^ 2) else 0)
        + ∑ u, ∑ v, (if G.Adj u v then x u * x v * (β * (nb G x u)⁻¹) else 0)
        + ∑ u, ∑ v, (if G.Adj u v then x u * x v * (β * (nb G x v)⁻¹) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hL, hsplit, hM] at key
  have hβt : β * t = 2 * ee G x := by rw [hβ]; field_simp
  have h1 : 2 * ee G x ≤ W / β ^ 2 := by linarith
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
  calc (2 * ee G x) ^ 3 = 2 * ee G x * (β * t) ^ 2 := by rw [hβt]; ring
    _ = 2 * ee G x * β ^ 2 * t ^ 2 := by ring
    _ ≤ W * t ^ 2 := h2
    _ = t ^ 2 * W := by ring

/-- Four-cycles: `(2e)⁴ ≤ t⁴ Σ_{u ~ v} x_u x_v e(N(u), N(v))`. -/
theorem cycle4 {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) :
    (2 * ee G x) ^ 4 ≤ (∑ u, x u) ^ 4 * ∑ u, x u * ∑ v, loc G x u v * cr G (loc G x u) (loc G x v) := by
  set t := ∑ u, x u with ht
  let a : Fin k → Fin k → ℝ := fun u v => if G.Adj u v then 1 else 0
  have ha : ∀ u v, a u v = a v u := fun u v => by simp only [a, G.adj_comm]
  have hnb : ∀ (y : Fin k → ℝ) v, nb G y v = ∑ u, a v u * y u := fun y v => by
    unfold nb; exact Finset.sum_congr rfl fun u _ => by simp only [a]; split_ifs <;> simp
  let cod : Fin k → Fin k → ℝ := fun v w => ∑ u, x u * (a u v * a u w)
  have hT : ∑ u, x u * ∑ v, loc G x u v * cr G (loc G x u) (loc G x v) = ∑ v, x v * ∑ w, x w * cod v w ^ 2 := by
    have hl : ∀ u v, loc G x u v = a u v * x v := fun u v => by unfold loc; simp only [a]; split_ifs <;> simp
    have e1 : ∑ u, x u * ∑ v, loc G x u v * cr G (loc G x u) (loc G x v)
        = ∑ u, ∑ v, ∑ w, ∑ z, x v * (x w * ((x u * (a u v * a u w)) * (x z * (a z v * a z w)))) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold cr
      simp only [Finset.mul_sum, hnb, hl]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
      rw [ha w z, ha v z]; ring
    rw [e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [cod]
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
  have hcod : ∑ v, x v * ∑ w, x w * cod v w = ∑ u, x u * nb G x u ^ 2 := by
    have e1 : ∀ u, x u * nb G x u ^ 2 = ∑ v, ∑ w, x v * (x w * (x u * (a u v * a u w))) := fun u => by
      rw [hnb, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [Finset.sum_congr rfl fun u _ => e1 u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [cod, Finset.mul_sum]
  have h2e : ∑ v, x v * nb G x v = 2 * ee G x := by unfold ee; ring
  have c1 := cauchy hx (nb G x)
  rw [h2e, ← ht, ← hcod] at c1
  have c2 := cauchy hx (fun v => ∑ w, x w * cod v w)
  have c3 : ∑ v, x v * (∑ w, x w * cod v w) ^ 2 ≤ t * ∑ v, x v * ∑ w, x w * cod v w ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := mul_le_mul_of_nonneg_left (cauchy hx (cod v)) (hx v)
    rw [← ht] at this; linarith
  rw [← ht] at c2
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun v _ => hx v
  set X := ∑ v, x v * ∑ w, x w * cod v w
  set Y := ∑ v, x v * ∑ w, x w * cod v w ^ 2
  rw [hT]
  have c4 : X ^ 2 ≤ t ^ 2 * Y := by
    refine c2.trans ?_
    have := mul_le_mul_of_nonneg_left c3 ht0; linarith
  calc (2 * ee G x) ^ 4 = ((2 * ee G x) ^ 2) ^ 2 := by ring
    _ ≤ (t * X) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) c1 2
    _ = t ^ 2 * X ^ 2 := by ring
    _ ≤ t ^ 2 * (t ^ 2 * Y) := mul_le_mul_of_nonneg_left c4 (sq_nonneg t)
    _ = t ^ 4 * Y := by ring

end Vector

end Cap
end DenseHalfK4Free
