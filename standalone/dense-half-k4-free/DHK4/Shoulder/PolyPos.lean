module

public import Mathlib.Tactic

/-! Positivity of a cubic on the unit square off a linear cut, checked with integers only. -/

@[expose] public section

namespace DHK4.Shoulder

/-- Integer cubic; `cij` is the coefficient of `u^i v^j`. -/
structure Cub where
  (c00 c10 c01 c20 c11 c02 c30 c21 c12 c03 : ℤ)

/-- Linear form `n0 + nx u + ny v`. -/
structure Lin where
  (n0 nx ny : ℤ)

namespace Cub

def ev (P : Cub) (u v : ℝ) : ℝ :=
  P.c00 + P.c10 * u + P.c01 * v + P.c20 * u ^ 2 + P.c11 * (u * v) + P.c02 * v ^ 2 +
    P.c30 * u ^ 3 + P.c21 * (u ^ 2 * v) + P.c12 * (u * v ^ 2) + P.c03 * v ^ 3

def lb (P : Cub) : ℤ :=
  P.c00 + min 0 P.c10 + min 0 P.c01 + min 0 P.c20 + min 0 P.c11 + min 0 P.c02 +
    min 0 P.c30 + min 0 P.c21 + min 0 P.c12 + min 0 P.c03

def xl (P : Cub) : Cub :=
  ⟨8 * P.c00, 4 * P.c10, 8 * P.c01, 2 * P.c20, 4 * P.c11, 8 * P.c02, P.c30, 2 * P.c21,
    4 * P.c12, 8 * P.c03⟩

def xr (P : Cub) : Cub :=
  ⟨8 * P.c00 + 4 * P.c10 + 2 * P.c20 + P.c30, 4 * P.c10 + 4 * P.c20 + 3 * P.c30,
    8 * P.c01 + 4 * P.c11 + 2 * P.c21, 2 * P.c20 + 3 * P.c30, 4 * P.c11 + 4 * P.c21,
    8 * P.c02 + 4 * P.c12, P.c30, 2 * P.c21, 4 * P.c12, 8 * P.c03⟩

def swap (P : Cub) : Cub :=
  ⟨P.c00, P.c01, P.c10, P.c02, P.c11, P.c20, P.c03, P.c12, P.c21, P.c30⟩

end Cub

namespace Lin

def ev (N : Lin) (u v : ℝ) : ℝ := N.n0 + N.nx * u + N.ny * v
def lb (N : Lin) : ℤ := N.n0 + min 0 N.nx + min 0 N.ny
def xl (N : Lin) : Lin := ⟨2 * N.n0, N.nx, 2 * N.ny⟩
def xr (N : Lin) : Lin := ⟨2 * N.n0 + N.nx, N.nx, 2 * N.ny⟩
def swap (N : Lin) : Lin := ⟨N.n0, N.ny, N.nx⟩

end Lin

/-- Halve the first variable, swap, repeat. -/
def refute : ℕ → Cub → Lin → Bool
  | 0, P, N => decide (0 < P.lb) || decide (0 < N.lb)
  | m + 1, P, N => decide (0 < P.lb) || decide (0 < N.lb) ||
      (refute m P.xl.swap N.xl.swap && refute m P.xr.swap N.xr.swap)

theorem min_mul_le (c : ℤ) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    ((min 0 c : ℤ) : ℝ) ≤ c * z := by
  rcases le_total 0 c with h | h
  · rw [min_eq_left h, Int.cast_zero]
    exact mul_nonneg (Int.cast_nonneg h) h0
  · rw [min_eq_right h]
    have : (c : ℝ) ≤ 0 := Int.cast_nonpos.mpr h
    nlinarith

theorem mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb hb0 zero_le_one).trans_eq (one_mul 1)

theorem Cub.lb_le (P : Cub) {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    (P.lb : ℝ) ≤ P.ev u v := by
  unfold Cub.lb Cub.ev
  push_cast [-Int.cast_min]
  have a2 := pow_le_one₀ (n := 2) hu hu1
  have a3 := pow_le_one₀ (n := 3) hu hu1
  have b2 := pow_le_one₀ (n := 2) hv hv1
  have b3 := pow_le_one₀ (n := 3) hv hv1
  have h1 := min_mul_le P.c10 hu hu1
  have h2 := min_mul_le P.c01 hv hv1
  have h3 := min_mul_le P.c20 (pow_nonneg hu 2) a2
  have h4 := min_mul_le P.c11 (mul_nonneg hu hv) (mul_le_one_aux hu1 hv hv1)
  have h5 := min_mul_le P.c02 (pow_nonneg hv 2) b2
  have h6 := min_mul_le P.c30 (pow_nonneg hu 3) a3
  have h7 := min_mul_le P.c21 (mul_nonneg (pow_nonneg hu 2) hv) (mul_le_one_aux a2 hv hv1)
  have h8 := min_mul_le P.c12 (mul_nonneg hu (pow_nonneg hv 2))
    (mul_le_one_aux hu1 (pow_nonneg hv 2) b2)
  have h9 := min_mul_le P.c03 (pow_nonneg hv 3) b3
  linarith

theorem Lin.lb_le (N : Lin) {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    (N.lb : ℝ) ≤ N.ev u v := by
  unfold Lin.lb Lin.ev
  push_cast [-Int.cast_min]
  have h1 := min_mul_le N.nx hu hu1
  have h2 := min_mul_le N.ny hv hv1
  linarith

theorem Cub.xl_ev (P : Cub) (u v : ℝ) : P.xl.swap.ev v (2 * u) = 8 * P.ev u v := by
  unfold Cub.xl Cub.swap Cub.ev; push_cast; ring

theorem Cub.xr_ev (P : Cub) (u v : ℝ) : P.xr.swap.ev v (2 * u - 1) = 8 * P.ev u v := by
  unfold Cub.xr Cub.swap Cub.ev; push_cast; ring

theorem Lin.xl_ev (N : Lin) (u v : ℝ) : N.xl.swap.ev v (2 * u) = 2 * N.ev u v := by
  unfold Lin.xl Lin.swap Lin.ev; push_cast; ring

theorem Lin.xr_ev (N : Lin) (u v : ℝ) : N.xr.swap.ev v (2 * u - 1) = 2 * N.ev u v := by
  unfold Lin.xr Lin.swap Lin.ev; push_cast; ring

theorem refute_sound (m : ℕ) : ∀ (P : Cub) (N : Lin), refute m P N = true →
    ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → N.ev u v ≤ 0 → 0 < P.ev u v := by
  have base : ∀ (P : Cub) (N : Lin), (0 < P.lb ∨ 0 < N.lb) →
      ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → N.ev u v ≤ 0 → 0 < P.ev u v := by
    intro P N h u v hu hu1 hv hv1 hN
    rcases h with h | h
    · exact lt_of_lt_of_le (Int.cast_pos.mpr h) (P.lb_le hu hu1 hv hv1)
    · exact absurd (lt_of_lt_of_le (Int.cast_pos.mpr h) (N.lb_le hu hu1 hv hv1))
        (not_lt.mpr hN)
  induction m with
  | zero =>
    intro P N h
    simp only [refute, Bool.or_eq_true, decide_eq_true_eq] at h
    exact base P N h
  | succ m ih =>
    intro P N h u v hu hu1 hv hv1 hN
    simp only [refute, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hl, hr⟩
    · exact base P N h u v hu hu1 hv hv1 hN
    rcases le_total u (1 / 2) with hc | hc
    · have := ih _ _ hl v (2 * u) hv hv1 (by linarith) (by linarith)
        (by rw [Lin.xl_ev]; linarith)
      rw [Cub.xl_ev] at this
      linarith
    · have := ih _ _ hr v (2 * u - 1) hv hv1 (by linarith) (by linarith)
        (by rw [Lin.xr_ev]; linarith)
      rw [Cub.xr_ev] at this
      linarith

/-- Round a rational cubic down to an integer one at scale `S`. -/
def roundCub (S : ℕ) (c : Fin 10 → ℚ) : Cub :=
  ⟨⌊c 0 * S⌋, ⌊c 1 * S⌋, ⌊c 2 * S⌋, ⌊c 3 * S⌋, ⌊c 4 * S⌋, ⌊c 5 * S⌋, ⌊c 6 * S⌋, ⌊c 7 * S⌋,
    ⌊c 8 * S⌋, ⌊c 9 * S⌋⟩

def evQ (c : Fin 10 → ℚ) (u v : ℝ) : ℝ :=
  c 0 + c 1 * u + c 2 * v + c 3 * u ^ 2 + c 4 * (u * v) + c 5 * v ^ 2 +
    c 6 * u ^ 3 + c 7 * (u ^ 2 * v) + c 8 * (u * v ^ 2) + c 9 * v ^ 3

theorem round_le (S : ℕ) (c : Fin 10 → ℚ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (roundCub S c).ev u v ≤ evQ c u v * S := by
  have h : ∀ q : ℚ, ((⌊q * S⌋ : ℤ) : ℝ) ≤ q * S := fun q => by
    have := Int.floor_le (q * (S : ℚ))
    exact_mod_cast this
  unfold roundCub Cub.ev evQ
  have m := fun (q : ℚ) (z : ℝ) (hz : 0 ≤ z) => mul_le_mul_of_nonneg_right (h q) hz
  have h0 := h (c 0)
  have h1 := m (c 1) u hu
  have h2 := m (c 2) v hv
  have h3 := m (c 3) (u ^ 2) (by positivity)
  have h4 := m (c 4) (u * v) (by positivity)
  have h5 := m (c 5) (v ^ 2) (by positivity)
  have h6 := m (c 6) (u ^ 3) (by positivity)
  have h7 := m (c 7) (u ^ 2 * v) (by positivity)
  have h8 := m (c 8) (u * v ^ 2) (by positivity)
  have h9 := m (c 9) (v ^ 3) (by positivity)
  linarith

/-- The checked statement in the original variables: `0 ≤ x ≤ X`, `0 ≤ y ≤ Yb`,
`y ≤ x + A`. Coefficient order `1, x, y, x², xy, y², x³, x²y, xy², y³`. -/
def cubOK (fuel S : ℕ) (X Yb A : ℚ) (c : Fin 10 → ℚ) : Bool :=
  decide (0 < X) && decide (0 < Yb) && decide (0 < S) &&
  refute fuel
    (roundCub S ![c 0, c 1 * X, c 2 * Yb, c 3 * X ^ 2, c 4 * (X * Yb), c 5 * Yb ^ 2,
      c 6 * X ^ 3, c 7 * (X ^ 2 * Yb), c 8 * (X * Yb ^ 2), c 9 * Yb ^ 3])
    ⟨⌊-A * S⌋, ⌊-X * S⌋, ⌊Yb * S⌋⟩

theorem cubOK_sound {fuel S : ℕ} {X Yb A : ℚ} {c : Fin 10 → ℚ} (h : cubOK fuel S X Yb A c = true)
    {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ X) (hy : 0 ≤ y) (hy1 : y ≤ Yb) (hA : y ≤ x + A) :
    0 < evQ c x y := by
  simp only [cubOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hX, hY⟩, hS⟩, h⟩ := h
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hY' : (0 : ℝ) < Yb := by exact_mod_cast hY
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hu : 0 ≤ x / X := div_nonneg hx hX'.le
  have hv : 0 ≤ y / Yb := div_nonneg hy hY'.le
  have eX : (X : ℝ) * (x / X) = x := mul_div_cancel₀ _ hX'.ne'
  have eY : (Yb : ℝ) * (y / Yb) = y := mul_div_cancel₀ _ hY'.ne'
  have hfl : ∀ q : ℚ, ((⌊q * S⌋ : ℤ) : ℝ) ≤ q * S := fun q => by
    have := Int.floor_le (q * (S : ℚ))
    exact_mod_cast this
  have h1 := refute_sound _ _ _ h (x / X) (y / Yb) hu ((div_le_one hX').mpr hx1) hv
    ((div_le_one hY').mpr hy1) (by
      unfold Lin.ev
      have a0 := hfl (-A)
      have a1 := mul_le_mul_of_nonneg_right (hfl (-X)) hu
      have a2 := mul_le_mul_of_nonneg_right (hfl Yb) hv
      have e1 : ((-X : ℚ) : ℝ) * S * (x / X) = -x * S := by
        push_cast; linear_combination (-(S : ℝ)) * eX
      have e2 : ((Yb : ℚ) : ℝ) * S * (y / Yb) = y * S := by
        linear_combination (S : ℝ) * eY
      rw [e1] at a1
      rw [e2] at a2
      push_cast at a0 a1 a2 ⊢
      have := mul_nonneg (by linarith : 0 ≤ x + A - y) hS'.le
      linarith)
  have h2 := h1.trans_le (round_le S _ hu hv)
  have h3 := (mul_pos_iff_of_pos_right hS').mp h2
  have e : evQ ![c 0, c 1 * X, c 2 * Yb, c 3 * X ^ 2, c 4 * (X * Yb), c 5 * Yb ^ 2,
      c 6 * X ^ 3, c 7 * (X ^ 2 * Yb), c 8 * (X * Yb ^ 2), c 9 * Yb ^ 3] (x / X) (y / Yb) =
      evQ c x y := by
    conv_rhs => rw [← eX, ← eY]
    unfold evQ
    simp only [Matrix.cons_val]
    push_cast
    ring
  rwa [e] at h3

end DHK4.Shoulder
