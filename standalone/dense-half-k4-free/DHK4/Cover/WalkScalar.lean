module

public import DHK4.Cover.WalkPath

/-! # The scalar inequalities behind (22), inner and outer part -/

@[expose] public section

namespace DHK4.Cover.Walk

noncomputable def RR (B z : ℝ) : ℝ := B + z - Real.sqrt (z * (z + 2 * B))

theorem RR_facts {B z : ℝ} (hB : 0 ≤ B) (hz : 0 < z) :
    0 ≤ RR B z ∧ 0 < 2 * z + 2 * B - RR B z ∧ RR B z * (2 * z + 2 * B - RR B z) = B ^ 2 := by
  have h0 : 0 ≤ z * (z + 2 * B) := by positivity
  have hs := Real.sq_sqrt h0
  have hs0 := Real.sqrt_nonneg (z * (z + 2 * B))
  unfold RR
  set s := Real.sqrt (z * (z + 2 * B))
  refine ⟨?_, by linarith, by nlinarith⟩
  have : s ≤ B + z := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    nlinarith [sq_nonneg B]
  linarith

theorem RR_mono {B1 B2 z : ℝ} (hB : 0 ≤ B1) (h : B1 ≤ B2) (hz : 0 < z) :
    RR B1 z ≤ RR B2 z ∧ RR B2 z ≤ RR B1 z + (B2 - B1) := by
  have a1 : 0 ≤ z * (z + 2 * B1) := by positivity
  have h2 : 0 ≤ B2 := hB.trans h
  have a2 : 0 ≤ z * (z + 2 * B2) := by positivity
  have hm : Real.sqrt (z * (z + 2 * B1)) ≤ Real.sqrt (z * (z + 2 * B2)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hz.le)
  have s1 := Real.sq_sqrt a1
  have s2 := Real.sq_sqrt a2
  have l1 : z ≤ Real.sqrt (z * (z + 2 * B1)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hz.le hB])
  unfold RR
  set r1 := Real.sqrt (z * (z + 2 * B1))
  set r2 := Real.sqrt (z * (z + 2 * B2))
  refine ⟨?_, by linarith⟩
  have h3 : (r2 - r1) * (r1 + r2) = 2 * z * (B2 - B1) := by nlinarith
  have h4 : (r2 - r1) * (2 * z) ≤ (r2 - r1) * (r1 + r2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : (2 * z) * (r2 - r1) ≤ (2 * z) * (B2 - B1) := by linarith
  have := le_of_mul_le_mul_left h5 (by linarith)
  linarith

theorem inner_quad {θ z c μ A d1 d2 m1 m2 η B1 z0 : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) (hm : m1 + m2 = μ) (hd : d1 + d2 ≤ A)
    (hg1 : 2 * (d1 - (1 - μ) * m1 / 4) ≤ η) (hg2 : 2 * (d2 - (1 - μ) * m2 / 4) ≤ η)
    (hB1 : B1 = μ * (1 - μ) / 4 - A + η) (hB0 : 0 ≤ B1)
    (hz0 : z0 = (4 * c - 1 / 4) / 2 - η) (hz : 0 < z0) :
    0 ≤ c - θ * (1 - θ) * (4 * c - (2 * A + μ ^ 2 / 4 + RR B1 z0)) - (1 - θ) * d1 - θ * d2
      + z ^ 2 - z * ((1 - θ) - θ) / 2 + z * ((1 - θ) * m1 - θ * m2) := by
  obtain ⟨hR0, hK0, hRK⟩ := RR_facts hB0 hz
  set R := RR B1 z0
  set K := 2 * z0 + 2 * B1 - R with hK
  obtain ⟨x, hx⟩ : ∃ x, x = θ - 1 / 2 := ⟨_, rfl⟩
  have hθ : θ = x + 1 / 2 := by linarith
  subst hθ
  obtain ⟨N, hN⟩ : ∃ N, N = A - d1 - d2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by linarith
  have hX2 : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hX0 := abs_nonneg x
  have hXs := sq_abs x
  -- the linear coefficient
  have hl : |4 * (d1 - d2) - (1 - μ) * (m1 - m2)| ≤ 4 * (B1 + N) := by
    subst hm
    rw [abs_le]; constructor <;> nlinarith
  have hlin : -(4 * (B1 + N) * |x|) ≤ (4 * (d1 - d2) - (1 - μ) * (m1 - m2)) * x := by
    have h2 := mul_le_mul_of_nonneg_right hl hX0
    rw [← abs_mul] at h2
    have := neg_abs_le ((4 * (d1 - d2) - (1 - μ) * (m1 - m2)) * x)
    linarith
  have hmm : (m1 - m2) ^ 2 ≤ μ ^ 2 := by subst hm; nlinarith [mul_nonneg hm1 hm2]
  have hNx : 0 ≤ N * (1 / 2 - |x|) := mul_nonneg hN0 (by linarith)
  have hq : 0 ≤ R - 4 * B1 * |x| + 4 * K * |x| ^ 2 := by
    have : 0 ≤ K * (R - 4 * B1 * |x| + 4 * K * |x| ^ 2) := by
      have e : K * (R - 4 * B1 * |x| + 4 * K * |x| ^ 2) = (B1 - 2 * K * |x|) ^ 2 := by
        linear_combination hRK
      rw [e]; exact sq_nonneg _
    exact nonneg_of_mul_nonneg_right this hK0
  rw [hXs] at hq
  have hsq := sq_nonneg (2 * z + x * (1 - μ) + (m1 - m2) / 2)
  have hid : 4 * (c - (x + 1 / 2) * (1 - (x + 1 / 2)) * (4 * c - (2 * A + μ ^ 2 / 4 + R))
      - (1 - (x + 1 / 2)) * d1 - (x + 1 / 2) * d2
      + z ^ 2 - z * ((1 - (x + 1 / 2)) - (x + 1 / 2)) / 2 + z * ((1 - (x + 1 / 2)) * m1 - (x + 1 / 2) * m2))
      = (2 * z + x * (1 - μ) + (m1 - m2) / 2) ^ 2 + (R + 2 * N + (μ ^ 2 - (m1 - m2) ^ 2) / 4)
        + (4 * (d1 - d2) - (1 - μ) * (m1 - m2)) * x + 4 * K * x ^ 2 := by
    rw [hK, hN, hz0, hB1, ← hm]; ring
  linarith

theorem outer_quad {θ z c b κ u D A P d Q d1 d2 e s1 s2 : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hκ : 0 < κ) (hz : b * (1 - θ) < z) (hb : 0 ≤ b)
    (hd10 : 0 ≤ d1) (hd20 : 0 ≤ d2) (hd12 : d1 + d2 ≤ A) (hP : 2 * A ≤ P) (hAc : A ≤ c)
    (hz2 : z ≤ (1 - θ) / 2) (hd0 : 0 ≤ d) (hdb : d ≤ b - 1 / 4) (hdD : (4 * c - 1 / 4) / 2 + D ≤ d / 2)
    (hQ : u / (2 * κ) ≤ Q) (hout : max 0 (Q - d) ^ 2 ≤ d ^ 2 + (4 * c - 1 / 4) / 4 - A)
    (he : e ≤ (1 - θ) * ((z - b * (1 - θ)) / κ) * u) (hs1 : 0 ≤ s1) (hs2 : s2 ≤ (1 - θ) * D) :
    0 ≤ c - θ * (1 - θ) * (4 * c - P) - (1 - θ) * d1 - θ * d2 - e
      + z ^ 2 - z * ((1 - θ) - θ) / 2 + (1 - θ) * s1 - θ * s2 := by
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - θ := ⟨_, rfl⟩
  have hθ : θ = 1 - p := by linarith
  have hp1 : 0 ≤ p := by linarith
  rw [← hp] at hz hz2 he hs2 ⊢
  have hppos : 0 < p := by nlinarith [mul_nonneg hb hp1]
  obtain ⟨y, hy⟩ : ∃ y, y = z / p - b := ⟨_, rfl⟩
  have hzy : z = p * (b + y) := by rw [hy]; field_simp; ring
  have hy0 : 0 < y := by
    rw [hzy] at hz; by_contra hn; push Not at hn
    nlinarith
  have he' : e ≤ p ^ 2 * (2 * (u / (2 * κ)) * y) := by
    refine he.trans (le_of_eq ?_)
    rw [hzy]; field_simp; ring
  have hm0 : 0 ≤ max 0 (Q - d) := le_max_left _ _
  have hmQ : Q - d ≤ max 0 (Q - d) := le_max_right _ _
  set m := max 0 (Q - d)
  have hkey : 0 ≤ (b + y - 1 / 4) ^ 2 + (4 * c - 1 / 4) / 4 - A - 2 * (u / (2 * κ)) * y := by
    have g1 : u / (2 * κ) * y ≤ (m + d) * y := mul_le_mul_of_nonneg_right (by linarith) hy0.le
    have g2 := mul_nonneg (sub_nonneg.mpr hdb) hy0.le
    have g3 : d ^ 2 ≤ (b - 1 / 4) ^ 2 := pow_le_pow_left₀ hd0 hdb 2
    nlinarith [sq_nonneg (y - m)]
  have t1 := mul_nonneg (sq_nonneg p) hkey
  have t2 : 0 ≤ θ * p * ((b + y - 1 / 4) / 2 - (4 * c - 1 / 4) / 2 - D) :=
    mul_nonneg (mul_nonneg h0 hp1) (by linarith)
  have t3 : 0 ≤ θ ^ 2 * (c - A) := mul_nonneg (sq_nonneg θ) (by linarith)
  have t4 : 0 ≤ θ * p * (P - 2 * A) := mul_nonneg (mul_nonneg h0 hp1) (by linarith)
  have t5 : p * d1 + θ * d2 ≤ A := by nlinarith [mul_nonneg h0 hd10, mul_nonneg hp1 hd20]
  have t6 : 0 ≤ p * s1 := mul_nonneg hp1 hs1
  have t7 : θ * s2 ≤ θ * (p * D) := mul_le_mul_of_nonneg_left hs2 h0
  have hid : c - θ * p * (4 * c - P) - A - p ^ 2 * (2 * (u / (2 * κ)) * y)
      + z ^ 2 - z * (p - θ) / 2 - θ * (p * D)
      = p ^ 2 * ((b + y - 1 / 4) ^ 2 + (4 * c - 1 / 4) / 4 - A - 2 * (u / (2 * κ)) * y)
        + θ * p * ((b + y - 1 / 4) / 2 - (4 * c - 1 / 4) / 2 - D) + θ ^ 2 * (c - A)
        + θ * p * (P - 2 * A) := by
    rw [hzy, hθ]; ring
  linarith

end DHK4.Cover.Walk
