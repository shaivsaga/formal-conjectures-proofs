module

public import BSharpCap.Walks
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Theorem B#, in reduced form, for finite weighted K4-free graphs

`C = N(y)` has mass `t = d(y)`, `Z` is the rest, `h = 1 - t`, `e = e(C)`. A split puts a fractional set `S ⊆ C` and `p Z` on side
A, with `|S| + p h = 1/2`. For an edge `u w` of `C` the set `S` runs from `0` through `N_C(u)` and `C \ N_C(w)` to `C`. If no split
has both sides `≤ c`, then at one point of the path **both** sides are `> c` (intermediate value theorem for the difference of the
two sides; no end point condition is needed).

At such a point the missing mass `x` between `S` and `Z` is eliminated by two linear combinations of the two sides:
weights `(1-θ, θ)` give `F ≥ 0`, weights `(1-p, p)` cancel `x` and also `S(y)`. This is `CondA`, `CondB`: polynomial conditions in
`(d, z, p, θ)`, without `x`, without square roots, and **without the flag algebra input T1**.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace Cap

open WeightedK4Free

/-! ### The conditions -/

/-- `c` minus the part of side A that does not depend on `S`, at missing mass `0`. -/
noncomputable def uu (h E p : ℝ) : ℝ := 425 / 6498 - p * h / 2 + p ^ 2 * (h ^ 2 - E)
/-- The combination with weights `(1-p, p)`: `x` cancels. -/
noncomputable def tt (h E D p : ℝ) : ℝ := 425 / 6498 - p * (1 - p) * (h - h ^ 2 + E - D)
/-- Mantel bound for the part of `C` on side B, whose mass is `1/2 - (1-p) h`. -/
noncomputable def mt (h p : ℝ) : ℝ := (1 / 2 - (1 - p) * h) ^ 2 / 4

/-- Middle segment of the path at parameter `θ ≤ p`. -/
def CondA (h E D κ p θ : ℝ) : Prop :=
  0 ≤ (1 - θ) * uu h E p + θ * (uu h E (1 - p) + (1 - p) * D) - θ * (1 - θ) * κ ∨
  p * (1 - θ) * κ ≤ tt h E D p ∨
  (1 - θ) * ((1 - p) * θ * κ) + (p - θ) * mt h p ≤ (1 - θ) * tt h E D p

/-- First segment of the path. `l` is a lower bound for `vol(N_C(u)) / |N_C(u)|`. -/
def CondB (h E D e l p : ℝ) : Prop :=
  0 ≤ uu h E p ∨ p * mt h p ≤ tt h E D p ∨ mt h p ≤ uu h E (1 - p) ∨ p * (e - l * (1 / 2 - p * h)) ≤ tt h E D p

/-- The admissible `p`: both sides of the split take a nonnegative mass from `C` and from `Z`. -/
def Win (h p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ 1 / 2 - p * h ∧ 0 ≤ 1 / 2 - (1 - p) * h

/-! ### Real inequalities at a point where both sides are bad -/

/-- Middle segment, `θ ≤ p`. -/
theorem seg2_aux {h E D Dt κ p θ x P Q r sA sB : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 ≤ θ) (h1 : θ ≤ p)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hr : 0 ≤ r) (hx : 0 ≤ x) (hD : D ≤ Dt) (hK : P + Q + r ≤ κ)
    (hA : sA = θ * P + θ ^ 2 * r) (hB : sB = (1 - θ) * Q + (1 - θ) ^ 2 * r) (hM : sB ≤ mt h p)
    (bA : uu h E p + p * x < sA) (bB : uu h E (1 - p) + (1 - p) * (Dt - x) < sB) (hc : CondA h E D κ p θ) : False := by
  have hq : 0 ≤ 1 - p := by linarith
  have ht : 0 ≤ 1 - θ := by linarith
  have hT : tt h E D p ≤ (1 - p) * (uu h E p + p * x) + p * (uu h E (1 - p) + (1 - p) * (Dt - x)) := by
    have := mul_nonneg (mul_nonneg hp0 hq) (sub_nonneg.mpr hD)
    unfold tt uu; linarith
  have hT' : tt h E D p < (1 - p) * sA + p * sB := by
    refine hT.trans_lt ?_
    rcases hp0.eq_or_lt with hp | hp
    · rw [← hp] at bA ⊢; linarith
    · have := mul_lt_mul_of_pos_left bB hp
      have := mul_le_mul_of_nonneg_left bA.le hq; linarith
  have hK0 : 0 ≤ P + Q + r := by positivity
  rcases hc with hc | hc | hc
  · have e1 : (1 - θ) * sA + θ * sB = θ * (1 - θ) * (P + Q + r) := by rw [hA, hB]; ring
    have e2 := mul_le_mul_of_nonneg_left hK (mul_nonneg h0 ht)
    have e3 : (1 - θ) * (uu h E p + p * x) + θ * (uu h E (1 - p) + (1 - p) * (Dt - x)) < (1 - θ) * sA + θ * sB := by
      rcases h0.eq_or_lt with hz | hz
      · rw [← hz]; linarith
      · have := mul_lt_mul_of_pos_left bB hz
        have := mul_le_mul_of_nonneg_left bA.le ht; linarith
    have e4 := mul_nonneg hx (sub_nonneg.mpr h1)
    have e5 := mul_nonneg (mul_nonneg h0 hq) (sub_nonneg.mpr hD)
    linarith
  · have e1 : (1 - p) * sA + p * sB ≤ p * (1 - θ) * (P + Q + r) := by
      have a1 := mul_nonneg hP (sub_nonneg.mpr h1)
      have a2 := mul_nonneg hr (mul_nonneg h0 (sub_nonneg.mpr h1))
      rw [hA, hB]; linarith
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hp0 ht)
    linarith
  · rcases ht.eq_or_lt with hz | hz
    · have hθ : θ = 1 := by linarith
      have hp : p = 1 := by linarith
      rw [hp, hB, hθ] at bB
      unfold uu at bB; norm_num at bB
    · have e1 : (1 - θ) * ((1 - p) * sA + p * sB) = (1 - θ) * ((1 - p) * θ * (P + Q + r)) + (p - θ) * sB := by
        rw [hA, hB]; ring
      have a1 := mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr h1)
      have a2 := mul_le_mul_of_nonneg_left hK (mul_nonneg ht (mul_nonneg hq h0))
      have a3 := mul_lt_mul_of_pos_left hT' hz
      linarith

/-- First segment. -/
theorem seg1_aux {h E D Dt e l p x sB : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hx : 0 ≤ x) (hx1 : x ≤ Dt) (hD : D ≤ Dt)
    (hM : sB ≤ mt h p) (hl : sB ≤ e - l * (1 / 2 - p * h))
    (bA : uu h E p + p * x < 0) (bB : uu h E (1 - p) + (1 - p) * (Dt - x) < sB) (hc : CondB h E D e l p) : False := by
  have hq : 0 ≤ 1 - p := by linarith
  have hT' : tt h E D p < p * sB := by
    have h1 := mul_nonneg (mul_nonneg hp0 hq) (sub_nonneg.mpr hD)
    have h2 : tt h E D p ≤ (1 - p) * (uu h E p + p * x) + p * (uu h E (1 - p) + (1 - p) * (Dt - x)) := by
      unfold tt uu; linarith
    rcases hp0.eq_or_lt with hp | hp
    · rw [← hp] at bA h2 ⊢; linarith
    · have := mul_lt_mul_of_pos_left bB hp
      have := mul_nonneg hq (neg_nonneg.mpr bA.le); linarith
  rcases hc with hc | hc | hc | hc
  · have := mul_nonneg hp0 hx; linarith
  · have := mul_le_mul_of_nonneg_left hM hp0; linarith
  · have := mul_nonneg hq (sub_nonneg.mpr hx1); linarith
  · have := mul_le_mul_of_nonneg_left hl hp0; linarith

/-- `CondA` and `CondB` on all admissible parameters. -/
structure Closed (h E D e κ l : ℝ) : Prop where
  A : ∀ p θ, Win h p → 0 ≤ θ → θ ≤ p → CondA h E D κ p θ
  B : ∀ p, Win h p → CondB h E D e l p

/-! ### The graph -/

variable {k : ℕ} (W : WeightedK4Free k)

/-- The complement of the neighbourhood. -/
noncomputable def rst (y u : Fin k) : ℝ := W.w u - W.nbh y u
/-- Mass of the missing pairs between the profile `x` and the rest. -/
noncomputable def mis (y : Fin k) (x : Fin k → ℝ) : ℝ := (∑ u, x u) * (1 - W.deg y) - cr W.G x (rst W y)

theorem rst_nonneg (y u : Fin k) : 0 ≤ rst W y u := sub_nonneg.mpr (W.nbh_le y u)
theorem rst_mass (y : Fin k) : ∑ u, rst W y u = 1 - W.deg y := by
  unfold rst; rw [Finset.sum_sub_distrib, W.w_sum, W.nbh_mass]

theorem mis_nonneg (y : Fin k) {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) : 0 ≤ mis W y x := by
  unfold mis cr
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun u _ => ?_
  rw [← mul_sub]
  exact mul_nonneg (hx u) (sub_nonneg.mpr ((nb_le_mass W.G (rst_nonneg W y) u).trans_eq (rst_mass W y)))

theorem mis_comb (y : Fin k) (A R B : Fin k → ℝ) (α β γ : ℝ) :
    mis W y (comb A R B α β γ) = α * mis W y A + β * mis W y R + γ * mis W y B := by
  unfold mis; rw [cr_comb, sum_comb]; ring

theorem mis_nbh (y : Fin k) :
    mis W y (W.nbh y) = W.deg y * (1 - W.deg y) - W.S y + 2 * ee W.G (W.nbh y) := by
  have h : cr W.G (W.nbh y) (rst W y) = W.S y - 2 * ee W.G (W.nbh y) := by
    unfold cr rst
    simp only [nb_sub, mul_sub, Finset.sum_sub_distrib]
    rw [W.S_eq]; unfold ee; ring
  unfold mis; rw [h, W.nbh_mass]; ring

/-- Edge mass outside `N(y)`. -/
noncomputable def eZ (y : Fin k) : ℝ := ee W.G (rst W y)
theorem eZ_nonneg (y : Fin k) : 0 ≤ eZ W y := ee_nonneg W.G (rst_nonneg W y)
theorem eZ_eq (y : Fin k) : eZ W y = W.density / 2 + ee W.G (W.nbh y) - W.S y := W.e_rest y

/-- Side A of the split `S + p Z`. -/
theorem side_eq (y : Fin k) (S : Fin k → ℝ) (p : ℝ) :
    ee W.G (fun u => S u + p * rst W y u)
      = ee W.G S + p * ((∑ u, S u) * (1 - W.deg y) - mis W y S) + p ^ 2 * eZ W y := by
  have h : ∑ v, S v * nb W.G (fun u => p * rst W y u) v = p * cr W.G S (rst W y) := by
    unfold cr; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [nb_smul]; ring
  rw [ee_add W.G S (fun u => p * rst W y u), ee_smul, h]
  unfold mis eZ; ring

/-- One of the two sides of a split `(S + p Z, S' + (1-p) Z)` is `> c`. -/
theorem split {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (y : Fin k) {S S' : Fin k → ℝ}
    (hS : ∀ u, 0 ≤ S u) (hS' : ∀ u, 0 ≤ S' u) (hC : ∀ u, S u + S' u = W.nbh y u) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm : ∑ u, S u + p * (1 - W.deg y) = 1 / 2) :
    (425 / 6498 : ℝ) < max (ee W.G (fun u => S u + p * rst W y u)) (ee W.G (fun u => S' u + (1 - p) * rst W y u)) := by
  obtain ⟨M, hM, hA⟩ := hF
  rw [c_val] at hM
  have h := hA.profile (x := fun u => S u + p * rst W y u)
    (fun u => add_nonneg (hS u) (mul_nonneg hp0 (rst_nonneg W y u)))
    (fun u => by
      have h1 := mul_nonneg (sub_nonneg.mpr hp1) (rst_nonneg W y u)
      have h2 := hC u; have h3 := hS' u; have h4 : rst W y u = W.w u - W.nbh y u := rfl
      rw [h4] at h1 ⊢; linarith)
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, rst_mass]; exact hm)
  have e : (fun u => W.w u - (S u + p * rst W y u)) = fun u => S' u + (1 - p) * rst W y u := by
    funext u
    have h2 := hC u; have h4 : rst W y u = W.w u - W.nbh y u := rfl
    rw [h4]; linarith
  rw [e] at h
  exact hM.trans_le h

/-- Mantel inside the neighbourhood. -/
theorem mantel_sub (y : Fin k) {x : Fin k → ℝ} (h0 : ∀ u, 0 ≤ x u) (h1 : ∀ u, x u ≤ W.nbh y u) :
    ee W.G x ≤ (∑ u, x u) ^ 2 / 4 := by
  refine mantel W.G h0 (W.triFree_nbhd y fun u hu => ?_)
  by_contra h
  have h2 := h1 u
  have : W.nbh y u = 0 := by simp [nbh, h]
  exact hu (le_antisymm (h2.trans_eq this) (h0 u))

/-! ### The path and the bad point -/

/-- The three weights of the path, `τ ∈ [0, 3]`. -/
noncomputable def wt (i τ : ℝ) : ℝ := max 0 (min 1 (τ - i))

theorem wt_mem (i τ : ℝ) : 0 ≤ wt i τ ∧ wt i τ ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem wt_mono (i : ℝ) : Monotone (wt i) := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (by linarith))
theorem wt_cont (i : ℝ) : Continuous (wt i) := by unfold wt; fun_prop
theorem wt_zero {i τ : ℝ} (h : τ ≤ i) : wt i τ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
theorem wt_one {i τ : ℝ} (h : i + 1 ≤ τ) : wt i τ = 1 := by
  unfold wt; rw [min_eq_left (by linarith)]; norm_num

/-- **Bad point.** If no split has both sides `≤ c`, then on the path `0 → A → A + R → C` some point has both sides `> c`. -/
theorem bad_point {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (y : Fin k) (hd1 : W.deg y < 1)
    {A R B : Fin k → ℝ} (hA : ∀ u, 0 ≤ A u) (hR : ∀ u, 0 ≤ R u) (hB : ∀ u, 0 ≤ B u)
    (hC : ∀ u, A u + R u + B u = W.nbh y u) :
    ∃ τ p : ℝ, Win (1 - W.deg y) p ∧
      ∑ u, comb A R B (wt 0 τ) (wt 1 τ) (wt 2 τ) u + p * (1 - W.deg y) = 1 / 2 ∧
      (425 / 6498 : ℝ) < ee W.G (fun u => comb A R B (wt 0 τ) (wt 1 τ) (wt 2 τ) u + p * rst W y u) ∧
      (425 / 6498 : ℝ) < ee W.G
        (fun u => comb A R B (1 - wt 0 τ) (1 - wt 1 τ) (1 - wt 2 τ) u + (1 - p) * rst W y u) := by
  set t := W.deg y with ht
  have hh : 0 < 1 - t := by linarith
  have ht0 : 0 ≤ t := W.deg_nonneg y
  let S : ℝ → Fin k → ℝ := fun τ => comb A R B (wt 0 τ) (wt 1 τ) (wt 2 τ)
  let S' : ℝ → Fin k → ℝ := fun τ => comb A R B (1 - wt 0 τ) (1 - wt 1 τ) (1 - wt 2 τ)
  have comb0 : ∀ {α β γ : ℝ}, 0 ≤ α → 0 ≤ β → 0 ≤ γ → ∀ u, 0 ≤ comb A R B α β γ u := fun h1 h2 h3 u =>
    add_nonneg (add_nonneg (mul_nonneg h1 (hA u)) (mul_nonneg h2 (hR u))) (mul_nonneg h3 (hB u))
  have hS0 : ∀ τ u, 0 ≤ S τ u := fun τ => comb0 (wt_mem 0 τ).1 (wt_mem 1 τ).1 (wt_mem 2 τ).1
  have hS'0 : ∀ τ u, 0 ≤ S' τ u := fun τ => comb0 (sub_nonneg.mpr (wt_mem 0 τ).2) (sub_nonneg.mpr (wt_mem 1 τ).2)
    (sub_nonneg.mpr (wt_mem 2 τ).2)
  have hSC : ∀ τ u, S τ u + S' τ u = W.nbh y u := fun τ u => by
    rw [← hC u]; simp only [S, S', comb]; ring
  let σ : ℝ → ℝ := fun τ => ∑ u, S τ u
  have hσ : ∀ τ, σ τ = wt 0 τ * ∑ u, A u + wt 1 τ * ∑ u, R u + wt 2 τ * ∑ u, B u := fun τ => sum_comb A R B _ _ _
  have hσ' : ∀ τ, ∑ u, S' τ u = t - σ τ := fun τ => by
    rw [ht, ← W.nbh_mass y, ← Finset.sum_congr rfl fun u _ => hSC τ u, Finset.sum_add_distrib]; ring
  have w0 := wt_cont 0
  have w1 := wt_cont 1
  have w2 := wt_cont 2
  have σc : Continuous σ := by rw [funext hσ]; fun_prop
  have σm : Monotone σ := fun a b hab => by
    rw [hσ, hσ]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (wt_mono 0 hab) (Finset.sum_nonneg fun u _ => hA u))
      (mul_le_mul_of_nonneg_right (wt_mono 1 hab) (Finset.sum_nonneg fun u _ => hR u)))
      (mul_le_mul_of_nonneg_right (wt_mono 2 hab) (Finset.sum_nonneg fun u _ => hB u))
  have σ0 : σ 0 = 0 := by rw [hσ, wt_zero le_rfl, wt_zero (by norm_num), wt_zero (by norm_num)]; ring
  have σ3 : σ 3 = t := by
    rw [hσ, wt_one (by norm_num), wt_one (by norm_num), wt_one (by norm_num), ht, ← W.nbh_mass y,
      ← Finset.sum_congr rfl fun u _ => hC u, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  let p : ℝ → ℝ := fun τ => (1 / 2 - σ τ) / (1 - t)
  have hp : ∀ τ, p τ * (1 - t) = 1 / 2 - σ τ := fun τ => div_mul_cancel₀ _ hh.ne'
  have pc : Continuous p := by fun_prop
  have hwin : ∀ τ, 0 ≤ σ τ → σ τ ≤ t → t - 1 / 2 ≤ σ τ → σ τ ≤ 1 / 2 → Win (1 - t) (p τ) := fun τ h1 h2 h3 h4 =>
    ⟨div_nonneg (by linarith) hh.le, (div_le_one hh).mpr (by linarith), by rw [hp]; linarith,
      by rw [sub_mul, hp]; linarith⟩
  have hσr : ∀ τ, 0 ≤ σ τ ∧ σ τ ≤ t := fun τ =>
    ⟨Finset.sum_nonneg fun u _ => hS0 τ u, by
      have := Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) => hS'0 τ u
      rw [hσ'] at this; linarith⟩
  let eA : ℝ → ℝ := fun τ => ee W.G (fun u => S τ u + p τ * rst W y u)
  let eB : ℝ → ℝ := fun τ => ee W.G (fun u => S' τ u + (1 - p τ) * rst W y u)
  have econt : ∀ f : ℝ → Fin k → ℝ, (∀ u, Continuous fun τ => f τ u) → Continuous fun τ => ee W.G (f τ) := by
    intro f hf
    unfold ee nb
    refine continuous_const.mul (continuous_finsetSum _ fun v _ => (hf v).mul (continuous_finsetSum _ fun u _ => ?_))
    split_ifs; exacts [hf u, continuous_const]
  have cA : Continuous eA := econt _ fun u => by simp only [S, comb]; fun_prop
  have cB : Continuous eB := econt _ fun u => by simp only [S', comb]; fun_prop
  -- it is enough to find two points of the window with opposite signs of `eA - eB`
  have fin : ∀ a b, 0 ≤ eA a - eB a → eA b - eB b ≤ 0 → t - 1 / 2 ≤ σ a → σ a ≤ 1 / 2 → t - 1 / 2 ≤ σ b → σ b ≤ 1 / 2 →
      ∃ τ p : ℝ, Win (1 - t) p ∧ ∑ u, S τ u + p * (1 - t) = 1 / 2 ∧
        (425 / 6498 : ℝ) < ee W.G (fun u => S τ u + p * rst W y u) ∧
        (425 / 6498 : ℝ) < ee W.G (fun u => S' τ u + (1 - p) * rst W y u) := by
    intro a b ha hb a1 a2 b1 b2
    obtain ⟨τ, hτ, h0⟩ := intermediate_value_uIcc (a := a) (b := b) (f := fun τ => eA τ - eB τ)
      (cA.sub cB).continuousOn (Set.mem_uIcc.mpr (Or.inr ⟨hb, ha⟩))
    have hs : t - 1 / 2 ≤ σ τ ∧ σ τ ≤ 1 / 2 := by
      rcases Set.mem_uIcc.mp hτ with h | h
      · exact ⟨a1.trans (σm h.1), (σm h.2).trans b2⟩
      · exact ⟨b1.trans (σm h.1), (σm h.2).trans a2⟩
    have hw := hwin τ (hσr τ).1 (hσr τ).2 hs.1 hs.2
    have hm : ∑ u, S τ u + p τ * (1 - t) = 1 / 2 := by rw [hp]; change σ τ + _ = _; ring
    have hmax := split hF y (hS0 τ) (hS'0 τ) (hSC τ) hw.1 hw.2.1 hm
    have h0' : eA τ = eB τ := by have : eA τ - eB τ = 0 := h0
                                 linarith
    change _ < max (eA τ) (eB τ) at hmax
    refine ⟨τ, p τ, hw, hm, ?_, ?_⟩
    · change _ < eA τ; rwa [← h0', max_self] at hmax
    · change _ < eB τ; rwa [h0', max_self] at hmax
  rcases le_or_gt (1 / 2) t with h12 | h12
  · -- at `σ = t - 1/2` side B lies in `C`, at `σ = 1/2` side A does
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3) σc.continuousOn
      (⟨by rw [σ0]; linarith, by rw [σ3]; linarith⟩ : t - 1 / 2 ∈ Set.Icc (σ 0) (σ 3))
    obtain ⟨b, -, hb⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3) σc.continuousOn
      (⟨by rw [σ0]; norm_num, by rw [σ3]; linarith⟩ : (1 / 2 : ℝ) ∈ Set.Icc (σ 0) (σ 3))
    have hpa : p a = 1 := by simp only [p]; rw [ha, div_eq_one_iff_eq hh.ne']; ring
    have hpb : p b = 0 := by simp only [p]; rw [hb]; norm_num
    have eBa : eB a ≤ 1 / 16 := by
      have h1 := mantel_sub W y (hS'0 a) (fun u => by have := hSC a u; have := hS0 a u; linarith)
      have h2 : ∑ u, S' a u = 1 / 2 := by rw [hσ', ha]; ring
      rw [h2] at h1
      simp only [eB, hpa, sub_self, zero_mul, add_zero]; linarith
    have eAb : eA b ≤ 1 / 16 := by
      have h1 := mantel_sub W y (hS0 b) (fun u => by have := hSC b u; have := hS'0 b u; linarith)
      change _ ≤ σ b ^ 2 / 4 at h1
      rw [hb] at h1
      simp only [eA, hpb, zero_mul, add_zero]; linarith
    have big : ∀ τ, t - 1 / 2 ≤ σ τ → σ τ ≤ 1 / 2 → (425 / 6498 : ℝ) < max (eA τ) (eB τ) := fun τ h1 h2 =>
      have hw := hwin τ (hσr τ).1 (hσr τ).2 h1 h2
      split hF y (hS0 τ) (hS'0 τ) (hSC τ) hw.1 hw.2.1 (by rw [hp]; change σ τ + _ = _; ring)
    have ba := big a (by linarith) (by linarith)
    have bb := big b (by linarith) (by linarith)
    refine fin a b ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases lt_max_iff.mp ba with h | h <;> linarith
    · rcases lt_max_iff.mp bb with h | h <;> linarith
  · -- `t < 1/2`: the two ends of the path are the same split with the sides exchanged
    have hp03 : p 3 = 1 - p 0 := by
      simp only [p]; rw [σ0, σ3]; field_simp; ring
    have s0 : S' 0 = S 3 := by
      funext u; simp only [S, S']
      rw [wt_zero le_rfl, wt_zero (by norm_num), wt_zero (by norm_num), wt_one (by norm_num), wt_one (by norm_num),
        wt_one (by norm_num)]; norm_num
    have s3 : S' 3 = S 0 := by
      funext u; simp only [S, S']
      rw [wt_one (by norm_num), wt_one (by norm_num), wt_one (by norm_num), wt_zero le_rfl, wt_zero (by norm_num),
        wt_zero (by norm_num)]; norm_num
    have e1 : eB 0 = eA 3 := by simp only [eA, eB]; rw [s0, hp03]
    have e2 : eB 3 = eA 0 := by simp only [eA, eB]; rw [s3, hp03, sub_sub_cancel]
    rcases le_total 0 (eA 0 - eB 0) with h | h
    · exact fin 0 3 h (by rw [e2, ← e1]; linarith) (by rw [σ0]; linarith) (by rw [σ0]; norm_num)
        (by rw [σ3]; linarith) (by rw [σ3]; linarith)
    · exact fin 3 0 (by rw [e2, ← e1]; linarith) h (by rw [σ3]; linarith) (by rw [σ3]; linarith)
        (by rw [σ0]; linarith) (by rw [σ0]; norm_num)

/-! ### Choice of the edge -/

section Edge

variable (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]

/-- For an edge of a triangle-free profile: the two neighbourhoods are disjoint and independent. -/
theorem edge_parts {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hT : TriFreeOn G x) {u v : Fin k} (hu : x u ≠ 0) (hv : x v ≠ 0)
    (huv : G.Adj u v) :
    (∀ z, 0 ≤ x z - loc G x u z - loc G x v z) ∧ ee G (loc G x u) = 0 ∧ ee G (loc G x v) = 0 := by
  refine ⟨fun z => ?_, ee_zero G fun a b ha hb hab => ?_, ee_zero G fun a b ha hb hab => ?_⟩
  · by_cases hz : x z = 0
    · have h1 := loc_le G hx u z; have h2 := loc_le G hx v z; linarith
    unfold loc
    by_cases h1 : G.Adj u z
    · have h2 : ¬ G.Adj v z := fun h2 => hT u v z hu hv hz huv h1 h2
      simp [h1, h2]
    · split_ifs
      · simp
      · simpa using hx z
  · obtain ⟨h1, h2⟩ := loc_adj G ha; obtain ⟨h3, h4⟩ := loc_adj G hb
    exact hT u a b hu h2 h4 h1 h3 hab
  · obtain ⟨h1, h2⟩ := loc_adj G ha; obtain ⟨h3, h4⟩ := loc_adj G hb
    exact hT v a b hv h2 h4 h1 h3 hab

/-- **Edge choice.** Some edge `u v` has `K(uv) = e - e(N(u), N(v))` at most `2e - 8e²/t²` and at most `e - 8e³/t⁴`. -/
theorem exists_edge {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hT : TriFreeOn G x) (he : 0 < ee G x) :
    ∃ u v, x u ≠ 0 ∧ x v ≠ 0 ∧ G.Adj u v ∧
      (∑ a, x a) ^ 2 * (ee G x - cr G (loc G x u) (loc G x v)) ≤ 2 * ee G x * (∑ a, x a) ^ 2 - 8 * ee G x ^ 2 ∧
      (∑ a, x a) ^ 4 * (ee G x - cr G (loc G x u) (loc G x v)) ≤ ee G x * (∑ a, x a) ^ 4 - 8 * ee G x ^ 3 := by
  set t := ∑ a, x a with ht
  set e := ee G x with hedef
  let f : Fin k × Fin k → ℝ := fun q => cr G (loc G x q.1) (loc G x q.2)
  let E : Finset (Fin k × Fin k) := Finset.univ.filter fun q => x q.1 ≠ 0 ∧ x q.2 ≠ 0 ∧ G.Adj q.1 q.2
  have hne : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    refine he.ne' (ee_zero G fun u v hu hv huv => ?_)
    have : (u, v) ∈ E := by simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hu, hv, huv⟩
    rw [h] at this; simp at this
  obtain ⟨⟨u, v⟩, hq, hmax⟩ := Finset.exists_max_image E f hne
  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  set m := cr G (loc G x u) (loc G x v) with hm
  have h2e : ∑ v, x v * nb G x v = 2 * e := by rw [hedef]; unfold ee; ring
  have hle : ∀ a b, x a * (loc G x a b * cr G (loc G x a) (loc G x b)) ≤ x a * (loc G x a b * m) := fun a b => by
    by_cases ha : x a = 0
    · simp [ha]
    by_cases hb : loc G x a b = 0
    · simp [hb]
    obtain ⟨h1, h2⟩ := loc_adj G hb
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hmax (a, b) (by simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨ha, h2, h1⟩))
      (loc_nonneg G hx a b)) (hx a)
  have hsum : ∑ a, x a * ∑ b, loc G x a b * cr G (loc G x a) (loc G x b) ≤ 2 * e * m := by
    have h1 : ∑ a, x a * ∑ b, loc G x a b * m = 2 * e * m := by
      rw [← h2e, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, loc_mass]; ring
    rw [← h1]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hle a b
  refine ⟨u, v, hq.1, hq.2.1, hq.2.2, ?_, ?_⟩
  · -- walks with three edges
    have hvol : ∀ a b, x a * (loc G x a b * (cr G (loc G x a) x + cr G (loc G x b) x - e))
        ≤ x a * (loc G x a b * cr G (loc G x a) (loc G x b)) := fun a b => by
      by_cases ha : x a = 0
      · simp [ha]
      by_cases hb : loc G x a b = 0
      · simp [hb]
      obtain ⟨h1, h2⟩ := loc_adj G hb
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (loc_nonneg G hx a b)) (hx a)
      obtain ⟨hR, eA, eB⟩ := edge_parts G hx hT ha h2 h1
      have hc : x = comb (loc G x a) (fun z => x z - loc G x a z - loc G x b z) (loc G x b) 1 1 1 := by
        funext z; unfold comb; ring
      have e1 := ee_comb G (loc G x a) (fun z => x z - loc G x a z - loc G x b z) (loc G x b) 1 1 1
      rw [← hc, eA, eB] at e1
      have e2 := cr_comb G (loc G x a) (fun z => x z - loc G x a z - loc G x b z) (loc G x b) (loc G x a) 1 1 1
      rw [← hc, ee_self, eA, cr_comm G x, cr_comm G _ (loc G x a), cr_comm G (loc G x b)] at e2
      have e3 := cr_comb G (loc G x a) (fun z => x z - loc G x a z - loc G x b z) (loc G x b) (loc G x b) 1 1 1
      rw [← hc, ee_self, eB, cr_comm G x] at e3
      have := ee_nonneg G hR
      linarith
    have h3 : ∑ a, x a * ∑ b, loc G x a b * (cr G (loc G x a) x + cr G (loc G x b) x - e)
        = 2 * ∑ a, x a * nb G x a * nb G (fun v => x v * nb G x v) a - 2 * e * e := by
      have a1 : ∑ a, x a * ∑ b, loc G x a b * cr G (loc G x a) x
          = ∑ a, x a * nb G x a * nb G (fun v => x v * nb G x v) a :=
        Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, loc_mass, cr_loc]; ring
      have a2 : ∑ a, x a * ∑ b, loc G x a b * cr G (loc G x b) x
          = ∑ a, x a * nb G x a * nb G (fun v => x v * nb G x v) a := by
        have : ∀ a, ∑ b, loc G x a b * cr G (loc G x b) x = nb G (fun b => x b * cr G (loc G x b) x) a := fun a =>
          cr_loc_mul G x _ a
        simp only [this]
        rw [pair_comm]
        exact Finset.sum_congr rfl fun a _ => by rw [cr_loc]; ring
      have a3 : ∑ a, x a * ∑ b, loc G x a b * e = 2 * e * e := by
        rw [← h2e, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, loc_mass]; ring
      have : ∀ a, x a * ∑ b, loc G x a b * (cr G (loc G x a) x + cr G (loc G x b) x - e)
          = x a * ∑ b, loc G x a b * cr G (loc G x a) x + x a * ∑ b, loc G x a b * cr G (loc G x b) x
            - x a * ∑ b, loc G x a b * e := fun a => by
        rw [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun b _ => by ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, a1, a2, a3]; ring
    have h4 : ∑ a, x a * ∑ b, loc G x a b * (cr G (loc G x a) x + cr G (loc G x b) x - e) ≤ 2 * e * m := by
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) hsum
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => hvol a b
    rw [h3] at h4
    have h5 := walk3 G hx he
    rw [← ht, ← hedef] at h5
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg t)
    have h7 : 0 ≤ 2 * e * (t ^ 2 * m + e * t ^ 2 - 8 * e ^ 2) := by linarith
    have := nonneg_of_mul_nonneg_right h7 (by linarith : 0 < 2 * e)
    linarith
  · have h5 := cycle4 G hx
    rw [← ht, ← hedef] at h5
    have h6 := h5.trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ t ^ 4))
    have h7 : 0 ≤ 2 * e * (t ^ 4 * m - 8 * e ^ 3) := by linarith
    have := nonneg_of_mul_nonneg_right h7 (by linarith : 0 < 2 * e)
    linarith

end Edge

/-! ### Theorem B# -/

/-- The path argument for a decomposition `C = A + R + B` with `A`, `B` independent. -/
theorem path_false {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (y : Fin k) (hd1 : W.deg y < 1)
    {A R B : Fin k → ℝ} (hA : ∀ u, 0 ≤ A u) (hR : ∀ u, 0 ≤ R u) (hB : ∀ u, 0 ≤ B u)
    (hC : ∀ u, A u + R u + B u = W.nbh y u) (eA : ee W.G A = 0) (eB : ee W.G B = 0) {E D κ l : ℝ}
    (hE : eZ W y ≤ E) (hD : D ≤ mis W y (W.nbh y))
    (hK : cr W.G A R + cr W.G R B + ee W.G R ≤ κ)
    (hlA : l * ∑ u, A u ≤ cr W.G A R + cr W.G A B) (hlB : l * ∑ u, B u ≤ cr W.G R B + cr W.G A B)
    (hcl : Closed (1 - W.deg y) E D (ee W.G (W.nbh y)) κ l) : False := by
  obtain ⟨τ, p, hw, hm, bA, bB⟩ := bad_point hF y hd1 hA hR hB hC
  obtain ⟨hp0, hp1, hs1, hs2⟩ := hw
  set h := 1 - W.deg y with hh
  set α := wt 0 τ with hα
  set β := wt 1 τ with hβ
  set γ := wt 2 τ with hγ
  have mα := wt_mem 0 τ
  have mβ := wt_mem 1 τ
  have mγ := wt_mem 2 τ
  rw [← hα] at mα; rw [← hβ] at mβ; rw [← hγ] at mγ
  have hN : W.nbh y = comb A R B 1 1 1 := by funext u; rw [← hC u]; unfold comb; ring
  have hm' : ∑ u, comb A R B (1 - α) (1 - β) (1 - γ) u + (1 - p) * h = 1 / 2 := by
    have h1 : ∑ u, W.nbh y u = ∑ u, comb A R B α β γ u + ∑ u, comb A R B (1 - α) (1 - β) (1 - γ) u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [← hC u]; unfold comb; ring
    rw [W.nbh_mass] at h1; rw [hh] at hm ⊢; linarith
  have comb0 : ∀ {α β γ : ℝ}, 0 ≤ α → 0 ≤ β → 0 ≤ γ → ∀ u, 0 ≤ comb A R B α β γ u := fun h1 h2 h3 u =>
    add_nonneg (add_nonneg (mul_nonneg h1 (hA u)) (mul_nonneg h2 (hR u))) (mul_nonneg h3 (hB u))
  have S0 := comb0 mα.1 mβ.1 mγ.1
  have S0' := comb0 (sub_nonneg.mpr mα.2) (sub_nonneg.mpr mβ.2) (sub_nonneg.mpr mγ.2)
  have hsub : ∀ u, comb A R B α β γ u + comb A R B (1 - α) (1 - β) (1 - γ) u = W.nbh y u := fun u => by
    rw [← hC u]; unfold comb; ring
  have MA := mantel_sub W y S0 (fun u => by have := hsub u; have := S0' u; linarith)
  have MB := mantel_sub W y S0' (fun u => by have := hsub u; have := S0 u; linarith)
  have nA := mis_nonneg W y S0
  have nB := mis_nonneg W y S0'
  have hDt : mis W y (W.nbh y) = mis W y (comb A R B α β γ) + mis W y (comb A R B (1 - α) (1 - β) (1 - γ)) := by
    rw [hN, mis_comb, mis_comb, mis_comb]; ring
  rw [side_eq, ← hh] at bA bB
  have eC : ee W.G (W.nbh y) = ee W.G R + cr W.G A R + cr W.G A B + cr W.G R B := by
    rw [hN, ee_comb, eA, eB]; ring
  have sA := ee_comb W.G A R B α β γ
  have sB := ee_comb W.G A R B (1 - α) (1 - β) (1 - γ)
  rw [eA, eB] at sA sB
  have hAm := sum_comb A R B α β γ
  have hBm := sum_comb A R B (1 - α) (1 - β) (1 - γ)
  set x := mis W y (comb A R B α β γ)
  set x' := mis W y (comb A R B (1 - α) (1 - β) (1 - γ))
  set a := ∑ u, comb A R B α β γ u
  set b := ∑ u, comb A R B (1 - α) (1 - β) (1 - γ) u
  set FA := ee W.G (comb A R B α β γ)
  set FB := ee W.G (comb A R B (1 - α) (1 - β) (1 - γ))
  set P := cr W.G A R
  set Q := cr W.G R B
  set X := cr W.G A B
  set r := ee W.G R
  have P0 : 0 ≤ P := cr_nonneg W.G hA hR
  have Q0 : 0 ≤ Q := cr_nonneg W.G hR hB
  have r0 : 0 ≤ r := ee_nonneg W.G hR
  have ha : a = 1 / 2 - p * h := by linarith
  have hb : b = 1 / 2 - (1 - p) * h := by linarith
  have hEp := mul_le_mul_of_nonneg_left hE (sq_nonneg p)
  have hEq := mul_le_mul_of_nonneg_left hE (sq_nonneg (1 - p))
  have bA' : uu h E p + p * x < FA := by rw [ha] at bA; unfold uu; linarith
  have bB' : uu h E (1 - p) + (1 - p) * x' < FB := by rw [hb] at bB; unfold uu; linarith
  have MA' : FA ≤ mt h (1 - p) := by unfold mt; rw [ha] at MA; rw [sub_sub_cancel]; exact MA
  have MB' : FB ≤ mt h p := by unfold mt; rw [hb] at MB; exact MB
  have ex' : x' = (x + x') - x := by ring
  have ex : x = (x + x') - x' := by ring
  rw [hDt] at hD
  have w' : Win h (1 - p) := ⟨by linarith, by linarith, hs2, by rw [sub_sub_cancel]; exact hs1⟩
  rcases le_total τ 1 with h1 | h1
  · -- first segment
    have zβ : β = 0 := wt_zero h1
    have zγ : γ = 0 := wt_zero (by linarith)
    rw [zβ, zγ] at sA sB hAm
    refine seg1_aux (l := l) (x := x) (sB := FB) hp0 hp1 nA (by linarith) hD MB' ?_ (by linarith)
      (by rw [← ex']; exact bB') (hcl.B p ⟨hp0, hp1, hs1, hs2⟩)
    have := mul_le_mul_of_nonneg_left hlA mα.1
    rw [← ha, hAm, eC, sB]; linarith
  rcases le_total τ 2 with h2 | h2
  · -- middle segment
    have zα : α = 1 := wt_one (by linarith)
    have zγ : γ = 0 := wt_zero h2
    rw [zα, zγ] at sA sB
    rcases le_total β p with h3 | h3
    · exact seg2_aux (P := P) (Q := Q) (r := r) hp0 hp1 mβ.1 h3 P0 Q0 r0 nA hD (by linarith) (by linarith) (by linarith) MB' bA'
        (by rw [← ex']; exact bB') (hcl.A p β ⟨hp0, hp1, hs1, hs2⟩ mβ.1 h3)
    · exact seg2_aux (θ := 1 - β) (P := Q) (Q := P) (r := r) w'.1 w'.2.1 (by linarith [mβ.2]) (by linarith) Q0 P0 r0 nB hD
        (by linarith) (by rw [sB]; ring) (by rw [sA]; ring) MA' bB' (by rw [← ex, sub_sub_cancel]; exact bA')
        (hcl.A (1 - p) (1 - β) w' (by linarith [mβ.2]) (by linarith))
  · -- last segment
    have zα : α = 1 := wt_one (by linarith)
    have zβ : β = 1 := wt_one (by linarith)
    rw [zα, zβ] at sA sB hBm
    refine seg1_aux (l := l) (x := x') (sB := FA) w'.1 w'.2.1 nB (by linarith) hD MA' ?_ (by linarith)
      (by rw [← ex, sub_sub_cancel]; exact bA') (hcl.B (1 - p) w')
    have := mul_le_mul_of_nonneg_left hlB (sub_nonneg.mpr mγ.2)
    rw [← hb, hBm, eC, sA]; linarith

/-- Independent set of mass `a` in `C`, edges to the rest at least `e0 ≥ l (t - l)`: then at least `l a`. -/
theorem slope {t a V e0 l : ℝ} (hl0 : 0 ≤ l) (hl : 2 * l ≤ t) (h0 : l * (t - l) ≤ e0) (h1 : e0 ≤ V) (h2 : V ≤ a * (t - a)) :
    l * a ≤ V := by
  rcases le_or_gt a (t - l) with h | h
  · have := mul_le_mul_of_nonneg_left h hl0; linarith
  · exfalso
    have h3 : 0 < (a - l) * (a - (t - l)) := mul_pos (by linarith) (by linarith)
    linarith

/-- **Theorem B#** (reduced form, no T1). `d = d(y) ∈ (0, 1)`, `e = e(N(y))`; `E` bounds the edge mass outside `N(y)` from above,
`D` the missing mass from below; `κ` bounds every number that satisfies both edge bounds; `l` is the slope of Lemma 1.2.
If the polynomial conditions `Closed` hold, some split of `W` has both sides `≤ c`. -/
theorem bsharp {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (y : Fin k) (hd0 : 0 < W.deg y) (hd1 : W.deg y < 1)
    {E D κ l : ℝ} (hE : W.density / 2 + ee W.G (W.nbh y) - W.S y ≤ E)
    (hD : D ≤ W.deg y * (1 - W.deg y) - W.S y + 2 * ee W.G (W.nbh y))
    (hκ : ∀ K, W.deg y ^ 2 * K ≤ 2 * ee W.G (W.nbh y) * W.deg y ^ 2 - 8 * ee W.G (W.nbh y) ^ 2 →
      W.deg y ^ 4 * K ≤ ee W.G (W.nbh y) * W.deg y ^ 4 - 8 * ee W.G (W.nbh y) ^ 3 → K ≤ κ)
    (hl0 : 0 ≤ l) (hl1 : 2 * l ≤ W.deg y) (hl : l = 0 ∨ l * (W.deg y - l) ≤ ee W.G (W.nbh y) - κ)
    (hcl : Closed (1 - W.deg y) E D (ee W.G (W.nbh y)) κ l) : False := by
  have hx := W.nbh_nonneg y
  have hT : TriFreeOn W.G (W.nbh y) := W.triFree_nbhd y fun u hu => by
    by_contra h; exact hu (by simp [nbh, h])
  rw [← eZ_eq] at hE
  rw [← mis_nbh] at hD
  rcases (ee_nonneg W.G hx).eq_or_lt with he | he
  · -- no edge inside the neighbourhood
    have z : ∀ x : Fin k → ℝ, cr W.G x (fun _ => 0) = 0 := fun x => by simp [cr, nb]
    have z' : ∀ x : Fin k → ℝ, cr W.G (fun _ => 0) x = 0 := fun x => by simp [cr]
    have z2 : ee W.G (fun _ => 0) = 0 := by simp [ee]
    have hκ0 : 0 ≤ κ := hκ 0 (by rw [← he]; norm_num) (by rw [← he]; norm_num)
    have l0 : l = 0 := by
      rcases hl with hl | hl
      · exact hl
      rw [← he] at hl
      by_contra hne
      have := mul_pos (lt_of_le_of_ne hl0 (Ne.symm hne)) (by linarith : 0 < W.deg y - l)
      linarith
    refine path_false hF y hd1 (A := W.nbh y) (R := fun _ => 0) (B := fun _ => 0) hx (fun _ => le_rfl) (fun _ => le_rfl)
      (fun u => by ring) he.symm z2 hE hD ?_ ?_ ?_ hcl
    · rw [z, z, z2]; linarith
    · rw [z, l0]; norm_num
    · rw [z, z, l0]; norm_num
  · obtain ⟨u, v, hu, hv, huv, k1, k2⟩ := exists_edge W.G hx hT he
    obtain ⟨hR, eA, eB⟩ := edge_parts W.G hx hT hu hv huv
    rw [W.nbh_mass] at k1 k2
    have hK := hκ _ k1 k2
    have hA := loc_nonneg W.G hx u
    have hB := loc_nonneg W.G hx v
    set A := loc W.G (W.nbh y) u
    set B := loc W.G (W.nbh y) v
    let R : Fin k → ℝ := fun z => W.nbh y z - A z - B z
    have hR' : ∀ z, 0 ≤ R z := hR
    have hN : W.nbh y = comb A R B 1 1 1 := by funext z; simp only [comb, R]; ring
    have eC := ee_comb W.G A R B 1 1 1
    rw [← hN, eA, eB] at eC
    have r0 := ee_nonneg W.G hR'
    have P0 := cr_nonneg W.G hA hR'
    have Q0 := cr_nonneg W.G hR' hB
    have hmass := sum_comb A R B 1 1 1
    rw [← hN, W.nbh_mass] at hmass
    -- `cr x y ≤ |x| |y|`
    have crle : ∀ {x y : Fin k → ℝ}, (∀ u, 0 ≤ x u) → (∀ u, 0 ≤ y u) → cr W.G x y ≤ (∑ u, x u) * ∑ u, y u :=
      fun hx hy => by
        unfold cr; rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (nb_le_mass W.G hy v) (hx v)
    have c1 := crle hA hR'
    have c2 := crle hA hB
    have c3 := crle hR' hB
    refine path_false hF y hd1 hA hR' hB (fun z => by simp only [R]; ring) eA eB hE hD (by linarith) ?_ ?_ hcl
    · rcases hl with hl | hl
      · rw [hl]; linarith [cr_nonneg W.G hA hB]
      · refine slope (t := W.deg y) hl0 hl1 hl (by linarith) ?_
        have : W.deg y - ∑ u, A u = ∑ u, R u + ∑ u, B u := by linarith
        rw [this]; linarith
    · rcases hl with hl | hl
      · rw [hl]; linarith [cr_nonneg W.G hA hB]
      · refine slope (t := W.deg y) hl0 hl1 hl (by linarith) ?_
        have : W.deg y - ∑ u, B u = ∑ u, A u + ∑ u, R u := by linarith
        rw [this]; linarith

end Cap
end DenseHalfK4Free
