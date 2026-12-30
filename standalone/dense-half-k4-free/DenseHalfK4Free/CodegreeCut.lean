module

public import DenseHalfK4Free.Core

/-!
# The codegree half cut, live version (`opus_phase2/CODEGREE_CUT_PROOF.md`, sha256 `d06c401f...`)

Everything is proved from the graph: `L` is an arbitrary vertex subset with `|L| ≥ 1/2`, `IsKap κ` says that `κ` is the
largest mass in `L` of a common neighbourhood of an edge inside `H = Lᶜ`, and the only hypothesis on the weighting
is `FailsAt c`. Steps 1-6 are lemmas, not assumptions.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace CodegreeCut

variable {k : ℕ} (W : WeightedK4Free k)

/-- Mass of a vertex subset. -/
noncomputable def subsetMass (S : Fin k → Bool) : ℝ :=
  ∑ v : Fin k, if S v then W.w v else 0

/-- Weighted degree of `y` into `S`. -/
noncomputable def degIn (S : Fin k → Bool) (y : Fin k) : ℝ :=
  ∑ z : Fin k, if S z ∧ W.G.Adj y z then W.w z else 0

/-- Indicator of `I(x, y) = {z ∈ L : x ~ z ∧ y ~ z}`. -/
def commonNbrIn (Lset : Fin k → Bool) (x y z : Fin k) : Bool :=
  Lset z && decide (W.G.Adj x z) && decide (W.G.Adj y z)

/-- `|I(x, y)|`. -/
noncomputable def codegreeMass (Lset : Fin k → Bool) (x y : Fin k) : ℝ :=
  ∑ z : Fin k, if commonNbrIn W Lset x y z then W.w z else 0

/-- `κ` is the largest `|I(x, y)|` over the edges inside `H = Lᶜ`, and `0` if `H` has no edge. -/
def IsKap (Lset : Fin k → Bool) (κ : ℝ) : Prop :=
  (∀ x y, Lset x = false → Lset y = false → W.G.Adj x y → codegreeMass W Lset x y ≤ κ) ∧
  ((κ = 0 ∧ ∀ x y, Lset x = false → Lset y = false → ¬ W.G.Adj x y) ∨
    ∃ x y, Lset x = false ∧ Lset y = false ∧ W.G.Adj x y ∧ codegreeMass W Lset x y = κ)

/-- Such a `κ` always exists. -/
theorem exists_isKap (Lset : Fin k → Bool) : ∃ κ, IsKap W Lset κ := by
  let P := Finset.univ.filter fun p : Fin k × Fin k =>
    Lset p.1 = false ∧ Lset p.2 = false ∧ W.G.Adj p.1 p.2
  by_cases hP : P.Nonempty
  · obtain ⟨⟨x, y⟩, hp, hmax⟩ := P.exists_max_image (fun p => codegreeMass W Lset p.1 p.2) hP
    have h := (Finset.mem_filter.mp hp).2
    exact ⟨codegreeMass W Lset x y,
      fun x' y' h1 h2 h3 => hmax (x', y') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩),
      Or.inr ⟨x, y, h.1, h.2.1, h.2.2, rfl⟩⟩
  · have hno : ∀ x y, Lset x = false → Lset y = false → ¬ W.G.Adj x y := fun x y h1 h2 h3 =>
      hP ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩⟩
    exact ⟨0, fun x y h1 h2 h3 => absurd h3 (hno x y h1 h2), Or.inl ⟨rfl, hno⟩⟩

/-- Step 1: `I(x, y)` is independent when `x ~ y`. -/
theorem commonNbr_independent (Lset : Fin k → Bool) {x y z z' : Fin k}
    (hxy : W.G.Adj x y) (hz : commonNbrIn W Lset x y z = true)
    (hz' : commonNbrIn W Lset x y z' = true) : ¬ W.G.Adj z z' := by
  simp only [commonNbrIn, Bool.and_eq_true, decide_eq_true_eq] at hz hz'
  exact fun h => W.no_k4 hxy hz.1.2 hz'.1.2 hz.2 hz'.2 h

/--
  Row (A) (`CODEGREE_CUT_PROOF.md`):
  If every edge `xy` inside `H` satisfies `|I(x, y)| ≤ κ`, then for every `y ∈ H`,
  `e(N_L(y), N_H(y)) = ∑_{x ∈ N_H(y)} w(x) |I(x, y)| ≤ κ * b(y)`.
-/
theorem row_A_bound (Lset : Fin k → Bool) (κ : ℝ)
    (hκ : ∀ x y : Fin k, Lset x = false → Lset y = false → W.G.Adj x y →
      codegreeMass W Lset x y ≤ κ)
    (y : Fin k) (hyH : Lset y = false) :
    (∑ x : Fin k, if Lset x = false ∧ W.G.Adj y x then W.w x * codegreeMass W Lset x y else 0)
      ≤ κ * degIn W (fun v => !Lset v) y := by
  have hsum :
      (∑ x : Fin k, if Lset x = false ∧ W.G.Adj y x then W.w x * codegreeMass W Lset x y else 0)
        ≤ ∑ x : Fin k, if Lset x = false ∧ W.G.Adj y x then W.w x * κ else 0 := by
    apply Finset.sum_le_sum
    intro x _
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hκ x y h.1 hyH h.2.symm) (W.w_nonneg x)
    · exact le_rfl
  have hrhs :
      (∑ x : Fin k, if Lset x = false ∧ W.G.Adj y x then W.w x * κ else 0)
        = κ * degIn W (fun v => !Lset v) y := by
    unfold degIn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    cases hx : Lset x <;> simp [hx, mul_comm]
  linarith

/--
  Cell-level monotonicity of `ρ(λ, κ) = (1/2 - κ) / (λ - κ)` (`CODEGREE_CUT_PROOF.md`, `Ver::rhoLow`):
  for `1/2 ≤ λ ≤ l1` and `0 ≤ κ ≤ k1 < 1/2`, the cell lower bound
  `(1/2 - k1) / (l1 - k1)` is `≤ (1/2 - κ) / (λ - κ)`.
-/
theorem rho_cell_monotonicity {la l1 kap k1 : ℝ}
    (hla : 1 / 2 ≤ la) (hl1 : la ≤ l1)
    (hkap : kap ≤ k1) (hk1 : k1 < 1 / 2) :
    (1 / 2 - k1) / (l1 - k1) ≤ (1 / 2 - kap) / (la - kap) := by
  have hden1 : 0 < l1 - k1 := by linarith
  have hden2 : 0 < la - kap := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hid :
      (1 / 2 - kap) * (l1 - k1) - (1 / 2 - k1) * (la - kap)
        = (1 / 2 - kap) * (l1 - la) + (k1 - kap) * (la - 1 / 2) := by ring
  have ht1 : 0 ≤ (1 / 2 - kap) * (l1 - la) := mul_nonneg (by linarith) (by linarith)
  have ht2 : 0 ≤ (k1 - kap) * (la - 1 / 2) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- `e(L)`. -/
noncomputable def innerMass (Lset : Fin k → Bool) : ℝ := W.edgeMass (fun z => if Lset z then 1 else 0)

/-- `e(L, H)`. -/
noncomputable def crossMass (Lset : Fin k → Bool) : ℝ :=
  ∑ z, if Lset z then W.w z * degIn W (fun v => !Lset v) z else 0

/-- `ρ₀ = max(0, (1/2 - κ) / (λ - κ))`. -/
noncomputable def rho0 (la κ : ℝ) : ℝ := max 0 ((1 / 2 - κ) / (la - κ))

/-- The profile of a subset. -/
noncomputable def pr (S : Fin k → Bool) (z : Fin k) : ℝ := if S z then W.w z else 0

theorem pr_nonneg (S : Fin k → Bool) (z : Fin k) : 0 ≤ pr W S z := by
  unfold pr; split_ifs; exacts [W.w_nonneg z, le_rfl]

theorem pr_le (S : Fin k → Bool) (z : Fin k) : pr W S z ≤ W.w z := by
  unfold pr; split_ifs; exacts [le_rfl, W.w_nonneg z]

theorem degIn_eq (S : Fin k → Bool) (y : Fin k) : degIn W S y = nb W.G (pr W S) y := by
  unfold degIn nb pr
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h1 : S z = true <;> by_cases h2 : W.G.Adj y z <;> simp [h1, h2]

theorem deg_split (S : Fin k → Bool) (y : Fin k) :
    W.deg y = degIn W S y + degIn W (fun v => !S v) y := by
  rw [degIn_eq, degIn_eq, ← nb_add, W.deg_eq]
  congr 1; funext z
  cases h : S z <;> simp [pr, h]

theorem innerMass_eq (S : Fin k → Bool) : innerMass W S = ee W.G (pr W S) := by
  unfold innerMass
  rw [W.edgeMass_eq]
  congr 1; funext z
  unfold pr; cases S z <;> simp

theorem crossMass_eq (S : Fin k → Bool) :
    crossMass W S = ∑ z, pr W S z * degIn W (fun v => !S v) z := by
  unfold crossMass pr
  exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp

/-- An independent profile has no edge mass. -/
theorem ee_independent (I : Fin k → Bool) (hI : ∀ z z', I z = true → I z' = true → ¬ W.G.Adj z z') :
    ee W.G (pr W I) = 0 := by
  unfold ee nb pr
  rw [Finset.sum_eq_zero, mul_zero]
  intro z _
  by_cases hz : I z = true
  · rw [Finset.sum_eq_zero, mul_zero]
    intro z' _
    by_cases hz' : I z' = true
    · simp [hI z z' hz hz']
    · simp [hz']
  · simp [hz]

/-- Step 3: an edge inside `L` has at most one end in the independent set `I ⊆ L`, so `∫_I a ≤ e(L)`. -/
theorem step3 (Lset I : Fin k → Bool) (hIL : ∀ z, I z = true → Lset z = true)
    (hI : ∀ z z', I z = true → I z' = true → ¬ W.G.Adj z z') :
    ∑ z, pr W I z * degIn W Lset z ≤ innerMass W Lset := by
  have hdec : pr W Lset = fun z => pr W I z + pr W (fun z => Lset z && !I z) z := by
    funext z; unfold pr
    have := hIL z
    cases h1 : I z <;> cases h2 : Lset z <;> simp_all
  have h0 := ee_independent W I hI
  have h2 : ∑ z, pr W I z * nb W.G (pr W I) z = 0 := by
    have : ee W.G (pr W I) = 1 / 2 * ∑ z, pr W I z * nb W.G (pr W I) z := rfl
    linarith
  have hR := ee_nonneg W.G (pr_nonneg W (fun z => Lset z && !I z))
  rw [innerMass_eq, hdec, ee_add, h0]
  simp only [degIn_eq, hdec, nb_add, mul_add, Finset.sum_add_distrib]
  rw [h2]; linarith

/-- Steps 2, 4 and 5. In both cases the failing hypothesis gives one linear inequality on `I`:
with `A = ∫_I a`, `B = ∫_I b`,  `A + (1-ρ) B ≤ max(1, 2κ) (m/2 - c - ρ v)`. -/
theorem step45 (Lset I : Fin k → Bool) (c κ ρ : ℝ)
    (hIL : ∀ z, I z = true → Lset z = true)
    (hI : ∀ z z', I z = true → I z' = true → ¬ W.G.Adj z z')
    (hmass : subsetMass W I = κ)
    (hF : W.FailsAt c) (hc : 0 < c) (hla : 1 / 2 ≤ subsetMass W Lset)
    (hu : rho0 (subsetMass W Lset) κ * innerMass W Lset < c)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ rho0 (subsetMass W Lset) κ) :
    (∑ z, pr W I z * degIn W Lset z) + (1 - ρ) * (∑ z, pr W I z * degIn W (fun v => !Lset v) z)
      ≤ max 1 (2 * κ) * (W.density / 2 - c - ρ * crossMass W Lset) := by
  set la := subsetMass W Lset
  set R : Fin k → Bool := fun z => Lset z && !I z with hRdef
  set A := ∑ z, pr W I z * degIn W Lset z with hA
  set B := ∑ z, pr W I z * degIn W (fun v => !Lset v) z with hB
  have hκ0 : 0 ≤ κ := hmass ▸ Finset.sum_nonneg fun z _ => pr_nonneg W I z
  have hdec : pr W Lset = fun z => pr W I z + pr W R z := by
    funext z; unfold pr
    have := hIL z
    cases h1 : I z <;> cases h2 : Lset z <;> simp_all
  have hmL : la = κ + ∑ z, pr W R z := by
    have : la = ∑ z, pr W Lset z := rfl
    rw [this, hdec, Finset.sum_add_distrib, ← hmass]; rfl
  have hRm : 0 ≤ ∑ z, pr W R z := Finset.sum_nonneg fun z _ => pr_nonneg W R z
  have hI0 := ee_independent W I hI
  have hdA : ∑ z, pr W I z * W.deg z = A + B := by
    rw [hA, hB, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by rw [deg_split W Lset]; ring
  rcases lt_or_ge κ (1 / 2) with hS | hBig
  · -- Case S
    have hden : 0 < la - κ := by linarith
    have hr0 : rho0 la κ = (1 / 2 - κ) / (la - κ) :=
      max_eq_right (div_nonneg (by linarith) hden.le)
    set r := rho0 la κ
    have hrpos : 0 ≤ r := le_max_left _ _
    have hrle : r ≤ 1 := by rw [hr0]; exact (div_le_one hden).mpr (by linarith)
    have hrm : r * ∑ z, pr W R z = 1 / 2 - κ := by
      rw [hr0, show ∑ z, pr W R z = la - κ by linarith]; field_simp
    set X := ∑ z, pr W I z * nb W.G (pr W R) z with hX
    set Y := ee W.G (pr W R) with hY
    have hY0 : 0 ≤ Y := ee_nonneg W.G (pr_nonneg W R)
    have hX0 : 0 ≤ X := Finset.sum_nonneg fun z _ =>
      mul_nonneg (pr_nonneg W I z) (nb_nonneg W.G (pr_nonneg W R) z)
    have hinner : innerMass W Lset = X + Y := by
      rw [innerMass_eq, hdec, ee_add, hI0]; ring
    let x : Fin k → ℝ := fun z => pr W I z + r * pr W R z
    have hex : ee W.G x = r * X + r ^ 2 * Y := by
      change ee W.G (fun z => pr W I z + (fun u => r * pr W R u) z) = _
      rw [ee_add, hI0, ee_smul]
      have : ∑ z, pr W I z * nb W.G (fun u => r * pr W R u) z = r * X := by
        rw [hX, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by rw [nb_smul]; ring
      rw [this]; ring
    have hbound1 : ee W.G x ≤ r * innerMass W Lset := by
      rw [hex, hinner]; nlinarith [mul_nonneg hrpos hY0, mul_nonneg (mul_nonneg hrpos hY0) (sub_nonneg.mpr hrle)]
    have hx0 : ∀ z, 0 ≤ x z := fun z =>
      add_nonneg (pr_nonneg W I z) (mul_nonneg hrpos (pr_nonneg W R z))
    have hx1 : ∀ z, x z ≤ W.w z := by
      intro z
      have h1 : pr W I z + pr W R z = pr W Lset z := (congrFun hdec z).symm
      have h2 := pr_le W Lset z
      have h3 := mul_le_mul_of_nonneg_right hrle (pr_nonneg W R z)
      change pr W I z + r * pr W R z ≤ _
      linarith
    have hxm : ∑ z, x z = 1 / 2 := by
      change ∑ z, (pr W I z + r * pr W R z) = _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrm]
      have : ∑ z, pr W I z = κ := hmass
      linarith
    have hfail := hF.profile hx0 hx1 hxm
    have h1 : c ≤ ee W.G (fun z => W.w z - x z) := by
      rcases le_max_iff.mp hfail with h | h
      · linarith
      · exact h
    rw [ee_sub] at h1
    -- `∫_R a = X + 2 Y`
    have hRa : ∑ z, pr W R z * degIn W Lset z = X + 2 * Y := by
      simp only [degIn_eq, hdec, nb_add, mul_add, Finset.sum_add_distrib]
      rw [pair_comm W.G (pr W R) (pr W I)]
      have : Y = 1 / 2 * ∑ z, pr W R z * nb W.G (pr W R) z := rfl
      linarith
    set BR := ∑ z, pr W R z * degIn W (fun v => !Lset v) z with hBR
    have hBR0 : 0 ≤ BR := Finset.sum_nonneg fun z _ =>
      mul_nonneg (pr_nonneg W R z) (degIn_eq W _ z ▸ nb_nonneg W.G (pr_nonneg W _) z)
    have hv : crossMass W Lset = B + BR := by
      rw [crossMass_eq, hB, hBR, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by rw [congrFun hdec z]; ring
    have hxd : ∑ z, x z * nb W.G W.w z = A + B + r * (X + 2 * Y + BR) := by
      rw [← hRa, hBR, ← hdA, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← W.deg_eq, ← mul_add, ← deg_split W Lset]
      change (pr W I z + r * pr W R z) * _ = _
      ring
    have hm : ee W.G W.w = W.density / 2 := by rw [W.density_eq]; ring
    rw [hm, hxd, hex] at h1
    have hmain : A + B + r * BR ≤ W.density / 2 - c := by
      have e1 := mul_nonneg hrpos hY0
      have e2 := mul_nonneg e1 (sub_nonneg.mpr hrle)
      nlinarith
    have hmono := mul_le_mul_of_nonneg_right hρ hBR0
    rw [max_eq_left (by linarith : 2 * κ ≤ 1), hv]
    nlinarith
  · -- Case B
    have hκpos : 0 < κ := by linarith
    have hr : rho0 la κ = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hρz : ρ = 0 := le_antisymm (hr ▸ hρ) hρ0
    have ht0 : 0 ≤ 1 / (2 * κ) := by positivity
    have ht1 : 1 / (2 * κ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let x : Fin k → ℝ := fun z => 1 / (2 * κ) * pr W I z
    have hx0 : ∀ z, 0 ≤ x z := fun z => mul_nonneg ht0 (pr_nonneg W I z)
    have hx1 : ∀ z, x z ≤ W.w z := fun z =>
      (mul_le_of_le_one_left (pr_nonneg W I z) ht1).trans (pr_le W I z)
    have hxm : ∑ z, x z = 1 / 2 := by
      change ∑ z, 1 / (2 * κ) * pr W I z = _
      rw [← Finset.mul_sum, show ∑ z, pr W I z = κ from hmass]; field_simp
    have hex : ee W.G x = 0 := by
      change ee W.G (fun z => 1 / (2 * κ) * pr W I z) = 0
      rw [ee_smul, hI0, mul_zero]
    have h1 : c ≤ ee W.G (fun z => W.w z - x z) := by
      rcases le_max_iff.mp (hF.profile hx0 hx1 hxm) with h | h
      · linarith
      · exact h
    have hxd : ∑ z, x z * nb W.G W.w z = 1 / (2 * κ) * (A + B) := by
      rw [← hdA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [← W.deg_eq]; change _ * _ * _ = _; ring
    rw [ee_sub, hex, hxd, show ee W.G W.w = W.density / 2 by rw [W.density_eq]; ring] at h1
    have h2 : 1 / (2 * κ) * (A + B) ≤ W.density / 2 - c := by linarith
    have h3 : A + B = 2 * κ * (1 / (2 * κ) * (A + B)) := by field_simp
    rw [max_eq_right (by linarith : 1 ≤ 2 * κ), hρz]
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * κ)
    linarith

/-- Step 6, pointwise and summed: the hinge integral over `L` dominates the integral over `I ⊆ L`. -/
theorem hinge_ge (Lset I : Fin k → Bool) (hIL : ∀ z, I z = true → Lset z = true) (f : Fin k → ℝ) :
    ∑ z, pr W I z * f z ≤ ∑ z, if Lset z then W.w z * max 0 (f z) else 0 := by
  refine Finset.sum_le_sum fun z _ => ?_
  have hn := mul_nonneg (W.w_nonneg z) (le_max_left 0 (f z))
  by_cases h : I z = true
  · simp only [pr, h, hIL z h, ite_true]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (W.w_nonneg z)
  · simp only [pr, h, Bool.false_eq_true, ite_false, zero_mul]
    split_ifs; exacts [hn, le_rfl]

/-- An independent `I ⊆ L` of mass `κ` (Step 2). -/
theorem IsKap.witness {W : WeightedK4Free k} {Lset : Fin k → Bool} {κ : ℝ} (h : IsKap W Lset κ) :
    ∃ I : Fin k → Bool, (∀ z, I z = true → Lset z = true) ∧
      (∀ z z', I z = true → I z' = true → ¬ W.G.Adj z z') ∧ subsetMass W I = κ := by
  rcases h.2 with ⟨h0, _⟩ | ⟨x, y, _, _, hxy, hm⟩
  · exact ⟨fun _ => false, by simp, by simp, by simp [subsetMass, h0]⟩
  · refine ⟨commonNbrIn W Lset x y, fun z hz => ?_, fun z z' => commonNbr_independent W Lset hxy, hm⟩
    simp only [commonNbrIn, Bool.and_eq_true] at hz
    exact hz.1.1

/-- **Live Row (B).** For `L` with `|L| ≥ 1/2` in a weighting failing at `c > 0`, `κ` the maximal codegree mass,
`0 ≤ k0 ≤ κ`, `ρ₀ u < c` and `0 ≤ ρ ≤ ρ₀`:
`∫_L max(0, s - p a - q (a + (1-ρ) b)) ≥ s k0 - p u - q max(1, 2 k0) (m/2 - c - ρ v)`. -/
theorem row_B_live (Lset : Fin k → Bool) (c κ k0 ρ s p q : ℝ)
    (hF : W.FailsAt c) (hc : 0 < c) (hκ : IsKap W Lset κ)
    (hla : 1 / 2 ≤ subsetMass W Lset)
    (hu : rho0 (subsetMass W Lset) κ * innerMass W Lset < c)
    (_hk0 : 0 ≤ k0) (hk : k0 ≤ κ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ rho0 (subsetMass W Lset) κ)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    s * k0 - p * innerMass W Lset
        - q * max 1 (2 * k0) * (W.density / 2 - c - ρ * crossMass W Lset)
      ≤ ∑ z, if Lset z then W.w z * max 0 (s - p * degIn W Lset z
          - q * (degIn W Lset z + (1 - ρ) * degIn W (fun v => !Lset v) z)) else 0 := by
  obtain ⟨I, hIL, hI, hmass⟩ := hκ.witness
  have h3 := step3 W Lset I hIL hI
  have h45 := step45 W Lset I c κ ρ hIL hI hmass hF hc hla hu hρ0 hρ
  have h6 := hinge_ge W Lset I hIL (fun z => s - p * degIn W Lset z
    - q * (degIn W Lset z + (1 - ρ) * degIn W (fun v => !Lset v) z))
  set T := ∑ z, if Lset z then W.w z * max 0 (s - p * degIn W Lset z
          - q * (degIn W Lset z + (1 - ρ) * degIn W (fun v => !Lset v) z)) else 0
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun z _ => by
    split_ifs; exacts [mul_nonneg (W.w_nonneg z) (le_max_left _ _), le_rfl]
  set A := ∑ z, pr W I z * degIn W Lset z with hA
  set B := ∑ z, pr W I z * degIn W (fun v => !Lset v) z with hB
  have hexp : ∑ z, pr W I z * (s - p * degIn W Lset z
      - q * (degIn W Lset z + (1 - ρ) * degIn W (fun v => !Lset v) z))
      = s * κ - p * A - q * (A + (1 - ρ) * B) := by
    rw [← hmass, hA, hB]
    simp only [subsetMass, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    change _ = s * pr W I z - _ - _
    ring
  rw [hexp] at h6
  set u := innerMass W Lset
  set N := W.density / 2 - c - ρ * crossMass W Lset
  have hpA := mul_le_mul_of_nonneg_left h3 hp
  have hqA := mul_le_mul_of_nonneg_left h45 hq
  rcases lt_or_ge κ (1 / 2) with hS | hBig
  · rw [max_eq_left (by linarith : 2 * κ ≤ 1)] at hqA
    rw [max_eq_left (by linarith : 2 * k0 ≤ 1)]
    have := mul_le_mul_of_nonneg_left hk hs
    linarith
  · rw [max_eq_right (by linarith : 1 ≤ 2 * κ)] at hqA
    -- `k = max k0 (1/2)`, so `max 1 (2 k0) = 2 k` and `1/2 ≤ k ≤ κ`
    have hk2 : max 1 (2 * k0) = 2 * max k0 (1 / 2) := by
      rcases le_total k0 (1 / 2) with h | h
      · rw [max_eq_left (by linarith), max_eq_right h]; norm_num
      · rw [max_eq_right (by linarith), max_eq_left h]
    set kk := max k0 (1 / 2)
    have hkk1 : kk ≤ κ := max_le hk hBig
    have hkk0 : k0 ≤ kk := le_max_left _ _
    have hkk2 : 1 / 2 ≤ kk := le_max_right _ _
    rw [hk2]
    have hu0 : 0 ≤ u := by
      change 0 ≤ innerMass W Lset
      rw [innerMass_eq]; exact ee_nonneg W.G (pr_nonneg W Lset)
    have hsk := mul_le_mul_of_nonneg_left hkk0 hs
    rcases le_total 0 (s - 2 * q * N) with hpos | hneg
    · have := mul_le_mul_of_nonneg_right hkk1 hpos
      linarith
    · have h1 := mul_nonneg hp hu0
      have h2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ kk) hneg
      linarith

/-! ### Use on a cell `la ∈ [l0, l1]`, `κ ∈ [k0, k1]`, `u ≤ u1` -/

/-- Lower bound of `ρ₀` on the cell (`Ver::rhoLow`). -/
noncomputable def rhoLow (l1 k1 : ℝ) : ℝ := if k1 < 1 / 2 then (1 / 2 - k1) / (l1 - k1) else 0
/-- Upper bound of `ρ₀` on the cell (`Ver::rhoHigh`). -/
noncomputable def rhoHigh (l0 k0 : ℝ) : ℝ := if k0 < 1 / 2 then (1 / 2 - k0) / (l0 - k0) else 0

theorem rhoLow_nonneg {l1 k1 : ℝ} (hl : 1 / 2 ≤ l1) : 0 ≤ rhoLow l1 k1 := by
  unfold rhoLow; split_ifs; exacts [div_nonneg (by linarith) (by linarith), le_rfl]

theorem rhoLow_le {la l1 κ k1 : ℝ} (hla : 1 / 2 ≤ la) (hl : la ≤ l1) (hk : κ ≤ k1) :
    rhoLow l1 k1 ≤ rho0 la κ := by
  unfold rhoLow rho0; split_ifs with h
  · exact (rho_cell_monotonicity hla hl hk h).trans (le_max_right _ _)
  · exact le_max_left _ _

/-- `rhoHigh` bounds `ρ₀` on the whole cell, including the corner `l0 = 1/2`. -/
theorem rho0_le_rhoHigh {la l0 κ k0 : ℝ} (hl0 : 1 / 2 ≤ l0) (hl : l0 ≤ la) (hk : k0 ≤ κ) (hκ : κ ≤ la) :
    rho0 la κ ≤ rhoHigh l0 k0 := by
  unfold rhoHigh rho0
  rcases lt_or_ge κ (1 / 2) with h | h
  · rw [ite_eq_left (hk.trans_lt h)]
    exact max_le (div_nonneg (by linarith) (by linarith)) (rho_cell_monotonicity hl0 hl hk h)
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    split_ifs; exacts [div_nonneg (by linarith) (by linarith), le_rfl]

theorem IsKap.nonneg {W : WeightedK4Free k} {Lset : Fin k → Bool} {κ : ℝ} (h : IsKap W Lset κ) : 0 ≤ κ := by
  obtain ⟨I, _, _, hm⟩ := h.witness
  exact hm ▸ Finset.sum_nonneg fun z _ => pr_nonneg W I z

theorem IsKap.le_la {W : WeightedK4Free k} {Lset : Fin k → Bool} {κ : ℝ} (h : IsKap W Lset κ) :
    κ ≤ subsetMass W Lset := by
  obtain ⟨I, hIL, _, hm⟩ := h.witness
  rw [← hm]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hz : I z = true
  · simp [hz, hIL z hz]
  · simp only [hz, Bool.false_eq_true, ite_false]; exact pr_nonneg W Lset z

/-- **Live Row (B) as the verifier uses it on a leaf** (`Ver::hingeOK`): only cell data `l0, l1, k0, k1, u1` enter
the hypotheses `1/2 ≤ l0`, `0 ≤ k0`, `rhoHigh * u1 < c`, and the row uses `ρ = rhoLow`. -/
theorem row_B_cell (Lset : Fin k → Bool) (c κ l0 l1 k0 k1 u1 s p q : ℝ)
    (hF : W.FailsAt c) (hc : 0 < c) (hκ : IsKap W Lset κ)
    (h0 : 1 / 2 ≤ l0) (hl0 : l0 ≤ subsetMass W Lset) (hl1 : subsetMass W Lset ≤ l1)
    (hk00 : 0 ≤ k0) (hk0 : k0 ≤ κ) (hk1 : κ ≤ k1)
    (hu1 : innerMass W Lset ≤ u1) (hok : rhoHigh l0 k0 * u1 < c)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    s * k0 - p * innerMass W Lset
        - q * max 1 (2 * k0) * (W.density / 2 - c - rhoLow l1 k1 * crossMass W Lset)
      ≤ ∑ z, if Lset z then W.w z * max 0 (s - p * degIn W Lset z
          - q * (degIn W Lset z + (1 - rhoLow l1 k1) * degIn W (fun v => !Lset v) z)) else 0 := by
  have hla := h0.trans hl0
  refine row_B_live W Lset c κ k0 _ s p q hF hc hκ hla ?_ hk00 hk0
    (rhoLow_nonneg (hla.trans hl1)) (rhoLow_le hla hl1 hk1) hs hp hq
  have h1 := rho0_le_rhoHigh h0 hl0 hk0 hκ.le_la
  have h2 : 0 ≤ rho0 (subsetMass W Lset) κ := le_max_left _ _
  have h3 : 0 ≤ innerMass W Lset := by rw [innerMass_eq]; exact ee_nonneg W.G (pr_nonneg W Lset)
  exact (mul_le_mul h1 hu1 h3 (h2.trans h1)).trans_lt hok

/-- Per-edge inequality (1) of `4D-Cut-A`, formerly the hypothesis `hEdgeBound`: it is Step 3 plus the hinge. -/
theorem edge_bound (Lset : Fin k → Bool) (s : ℝ) {x y : Fin k} (hxy : W.G.Adj x y) :
    s * codegreeMass W Lset x y ≤
      (∑ z, if Lset z then W.w z * max 0 (s - degIn W Lset z) else 0) + innerMass W Lset := by
  have hIL : ∀ z, commonNbrIn W Lset x y z = true → Lset z = true := fun z hz => by
    simp only [commonNbrIn, Bool.and_eq_true] at hz; exact hz.1.1
  have h3 := step3 W Lset _ hIL fun z z' => commonNbr_independent W Lset hxy
  have h6 := hinge_ge W Lset _ hIL fun z => s - degIn W Lset z
  have : ∑ z, pr W (commonNbrIn W Lset x y) z * (s - degIn W Lset z)
      = s * codegreeMass W Lset x y - ∑ z, pr W (commonNbrIn W Lset x y) z * degIn W Lset z := by
    simp only [codegreeMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    change _ = s * pr W (commonNbrIn W Lset x y) z - _
    ring
  linarith

/-- `4D-Cut-A`, now with no hypothesis beyond K4-freeness (no `λ ≥ 1/2`, no failing hypothesis). -/
theorem cut_4D_A (Lset : Fin k → Bool) (s : ℝ) :
    s * (∑ x : Fin k, ∑ y : Fin k,
          if Lset x = false ∧ Lset y = false ∧ W.G.Adj x y
          then W.w x * W.w y * codegreeMass W Lset x y else 0)
      ≤ (∑ x : Fin k, ∑ y : Fin k,
          if Lset x = false ∧ Lset y = false ∧ W.G.Adj x y then W.w x * W.w y else 0) *
        ((∑ z : Fin k, if Lset z then W.w z * max 0 (s - degIn W Lset z) else 0) + innerMass W Lset) := by
  simp only [Finset.mul_sum, Finset.sum_mul (s := Finset.univ) (f := fun x : Fin k => ∑ y : Fin k, _)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with h
  · have := mul_le_mul_of_nonneg_left (edge_bound W Lset s h.2.2)
      (mul_nonneg (W.w_nonneg x) (W.w_nonneg y))
    linarith
  · simp

end CodegreeCut
end DenseHalfK4Free
