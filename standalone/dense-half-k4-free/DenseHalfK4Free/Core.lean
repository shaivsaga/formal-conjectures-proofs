module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite weighted K4-free graphs: definitions and the vector calculus

The definitions of `WeightedK4Free`, `FailsAt`, `FailsStrict`, `HasMinDeg`, `lam`, ... are those of the
Track 4 draft. Everything below them is proved here from scratch.
A *profile* is a vector `x : Fin k → ℝ` of vertex masses; `nb G x v` is its mass next to `v`
and `ee G x` its edge mass.
-/

@[expose] public section

namespace DenseHalfK4Free

/-- Exact extremal threshold `c = 425 / 6498`. -/
def cExt : ℚ := 425 / 6498
/-- Density `m(H0)`. -/
def mH0 : ℚ := 1850 / 3249
/-- Hub mass at `H0`. -/
def lamH0 : ℚ := 32 / 57
/-- Minimum weighted degree threshold `4 c`. -/
def dMin : ℚ := 850 / 3249
/-- Sparse threshold `8 c`. -/
def mSparse : ℚ := 1700 / 3249
/-- Upper density endpoint of Theorem L. -/
def mThmLHi : ℚ := 131 / 250
/-- Common endpoint of the two Theorem L slices. -/
def mThmLMid : ℚ := 1309 / 2500

/-- A finite weighted K4-free graph `(G, w)` normalized to total vertex mass `1`. -/
structure WeightedK4Free (k : ℕ) where
  G : SimpleGraph (Fin k)
  decAdj : DecidableRel G.Adj
  k4Free : G.CliqueFree 4
  w : Fin k → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i : Fin k, w i = 1

attribute [instance] WeightedK4Free.decAdj

section Vector

variable {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]

/-- Mass of the profile `x` adjacent to `v`. -/
noncomputable def nb (x : Fin k → ℝ) (v : Fin k) : ℝ := ∑ u, if G.Adj v u then x u else 0

/-- Edge mass of the profile `x` (each unordered edge once). -/
noncomputable def ee (x : Fin k → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ v, x v * nb G x v

theorem nb_add (x y : Fin k → ℝ) (v : Fin k) :
    nb G (fun u => x u + y u) v = nb G x v + nb G y v := by
  unfold nb
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp

theorem nb_smul (a : ℝ) (x : Fin k → ℝ) (v : Fin k) :
    nb G (fun u => a * x u) v = a * nb G x v := by
  unfold nb
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp

theorem nb_sub (x y : Fin k → ℝ) (v : Fin k) :
    nb G (fun u => x u - y u) v = nb G x v - nb G y v := by
  unfold nb
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp

theorem nb_mono {x y : Fin k → ℝ} (h : ∀ u, x u ≤ y u) (v : Fin k) : nb G x v ≤ nb G y v :=
  Finset.sum_le_sum fun u _ => by split_ifs; exacts [h u, le_rfl]

theorem nb_nonneg {x : Fin k → ℝ} (h : ∀ u, 0 ≤ x u) (v : Fin k) : 0 ≤ nb G x v :=
  Finset.sum_nonneg fun u _ => by split_ifs; exacts [h u, le_rfl]

theorem nb_le_mass {x : Fin k → ℝ} (h : ∀ u, 0 ≤ x u) (v : Fin k) : nb G x v ≤ ∑ u, x u :=
  Finset.sum_le_sum fun u _ => by split_ifs; exacts [le_rfl, h u]

/-- Double counting: the adjacency form is symmetric. -/
theorem pair_comm (x y : Fin k → ℝ) : ∑ v, x v * nb G y v = ∑ v, y v * nb G x v := by
  unfold nb
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · simp only [h, h.symm, ite_true]; ring
  · have h' : ¬ G.Adj v u := fun q => h q.symm
    simp [h, h']

theorem ee_nonneg {x : Fin k → ℝ} (h : ∀ u, 0 ≤ x u) : 0 ≤ ee G x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => mul_nonneg (h v) (nb_nonneg G h v))

theorem ee_add (x y : Fin k → ℝ) :
    ee G (fun u => x u + y u) = ee G x + ee G y + ∑ v, x v * nb G y v := by
  have h : ∑ v, (x v + y v) * nb G (fun u => x u + y u) v
      = ∑ v, x v * nb G x v + ∑ v, x v * nb G y v + (∑ v, y v * nb G x v + ∑ v, y v * nb G y v) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [nb_add]; ring
  unfold ee
  rw [h, pair_comm G y x]
  ring

theorem ee_smul (a : ℝ) (x : Fin k → ℝ) : ee G (fun u => a * x u) = a ^ 2 * ee G x := by
  unfold ee
  have h : ∑ v, a * x v * nb G (fun u => a * x u) v = a ^ 2 * ∑ v, x v * nb G x v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [nb_smul]; ring
  rw [h]; ring

theorem ee_sub (x y : Fin k → ℝ) :
    ee G (fun u => x u - y u) = ee G x + ee G y - ∑ v, y v * nb G x v := by
  have h1 := ee_add G x (fun u => (-1) * y u)
  have h2 : ∑ v, x v * nb G (fun u => (-1) * y u) v = -∑ v, y v * nb G x v := by
    rw [pair_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h2, ee_smul] at h1
  have h3 : (fun u => x u - y u) = fun u => x u + (-1) * y u := by funext u; ring
  rw [h3, h1]; ring

/-- Weighted Cauchy-Schwarz. -/
theorem cauchy {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (f : Fin k → ℝ) :
    (∑ v, x v * f v) ^ 2 ≤ (∑ v, x v) * ∑ v, x v * f v ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => √(x v)) (fun v => √(x v) * f v)
  have e1 : ∀ v, √(x v) * (√(x v) * f v) = x v * f v := fun v => by
    rw [← mul_assoc, Real.mul_self_sqrt (hx v)]
  have e2 : ∀ v, (√(x v)) ^ 2 = x v := fun v => Real.sq_sqrt (hx v)
  have e3 : ∀ v, (√(x v) * f v) ^ 2 = x v * f v ^ 2 := fun v => by rw [mul_pow, e2]
  simpa only [e1, e2, e3] using h

/-- No triangle on the support of `x`. -/
def TriFreeOn (x : Fin k → ℝ) : Prop :=
  ∀ u v z, x u ≠ 0 → x v ≠ 0 → x z ≠ 0 → G.Adj u v → G.Adj u z → G.Adj v z → False

/-- Weighted Mantel: a triangle-free profile of mass `t` has edge mass at most `t² / 4`. -/
theorem mantel {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hT : TriFreeOn G x) :
    ee G x ≤ (∑ v, x v) ^ 2 / 4 := by
  set t := ∑ v, x v with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun v _ => hx v
  have he0 := ee_nonneg G hx
  -- the two neighbourhoods of an edge are disjoint
  have hpt : ∀ u v, x u ≠ 0 → x v ≠ 0 → G.Adj u v → nb G x u + nb G x v ≤ t := by
    intro u v hu hv huv
    unfold nb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : x z = 0
    · simp [hz]
    by_cases h1 : G.Adj u z
    · have h2 : ¬ G.Adj v z := fun h2 => hT u v z hu hv hz huv h1 h2
      simp [h1, h2]
    · split_ifs
      · simp
      · simpa using hx z
  have hsum : ∑ u, ∑ v, (if G.Adj u v then x u * x v * (nb G x u + nb G x v) else 0)
      ≤ ∑ u, ∑ v, (if G.Adj u v then x u * x v * t else 0) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with h
    · by_cases hu : x u = 0
      · simp [hu]
      by_cases hv : x v = 0
      · simp [hv]
      exact mul_le_mul_of_nonneg_left (hpt u v hu hv h) (mul_nonneg (hx u) (hx v))
    · exact le_rfl
  have hR : ∑ u, ∑ v, (if G.Adj u v then x u * x v * t else 0) = 2 * ee G x * t := by
    unfold ee nb
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hL1 : ∑ u, ∑ v, (if G.Adj u v then x u * x v * nb G x u else 0) = ∑ u, x u * nb G x u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have : x u * nb G x u ^ 2 = ∑ v, x u * nb G x u * (if G.Adj u v then x v else 0) := by
      rw [← Finset.mul_sum]; change _ = _ * nb G x u; ring
    rw [this]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  have hL2 : ∑ u, ∑ v, (if G.Adj u v then x u * x v * nb G x v else 0) = ∑ u, x u * nb G x u ^ 2 := by
    rw [Finset.sum_comm, ← hL1]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : G.Adj u v
    · simp only [h, h.symm, ite_true]; ring
    · have h' : ¬ G.Adj v u := fun q => h q.symm
      simp [h, h']
  have hL : ∑ u, ∑ v, (if G.Adj u v then x u * x v * (nb G x u + nb G x v) else 0)
      = 2 * ∑ u, x u * nb G x u ^ 2 := by
    rw [two_mul]; nth_rw 1 [← hL1]; rw [← hL2]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hL, hR] at hsum
  have hcs := cauchy hx (nb G x)
  have h2e : ∑ v, x v * nb G x v = 2 * ee G x := by unfold ee; ring
  rw [h2e] at hcs
  have h4 : 4 * ee G x ^ 2 ≤ t ^ 2 * ee G x := by
    nlinarith [mul_le_mul_of_nonneg_left hsum ht0]
  rcases he0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have : 4 * ee G x ≤ t ^ 2 := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon hpos]
    linarith

end Vector

namespace WeightedK4Free

variable {k : ℕ} (W : WeightedK4Free k)

/-- Weighted degree. -/
noncomputable def deg (v : Fin k) : ℝ :=
  ∑ u : Fin k, if W.G.Adj v u then W.w u else 0

/-- Unordered weighted edge mass of the fractional set `F`. -/
noncomputable def edgeMass (F : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : Fin k, ∑ v : Fin k,
    if W.G.Adj u v then W.w u * W.w v * F u * F v else 0

/-- Edge density `m = 2 e(G)`. -/
noncomputable def density : ℝ :=
  ∑ v : Fin k, W.w v * W.deg v

/-- Balanced fractional bisection. -/
def IsBalancedSplit (F : Fin k → ℝ) : Prop :=
  (∀ v, 0 ≤ F v ∧ F v ≤ 1) ∧ (∑ v : Fin k, W.w v * F v = 1 / 2)

/-- Every balanced fractional split has a side `≥ t`. -/
def FailsAt (t : ℝ) : Prop :=
  ∀ F : Fin k → ℝ, W.IsBalancedSplit F → t ≤ max (W.edgeMass F) (W.edgeMass (fun v => 1 - F v))

/-- Every balanced fractional split has a side bounded away from `t`. -/
def FailsStrict (t : ℝ) : Prop :=
  ∃ M : ℝ, t < M ∧ W.FailsAt M

/-- Minimum degree on the support. -/
def HasMinDeg (δ : ℝ) : Prop :=
  ∀ v : Fin k, 0 < W.w v → δ ≤ W.deg v

/-- Low-degree mass `λ = |{d < 1/2}|`. -/
noncomputable def lam : ℝ :=
  ∑ v : Fin k, if W.deg v < 1 / 2 then W.w v else 0

/-- High-degree mass. -/
noncomputable def eta : ℝ :=
  1 - W.lam

/-- Internal low-side edge mass `u = e(L)`. -/
noncomputable def uMass : ℝ :=
  W.edgeMass (fun v => if W.deg v < 1 / 2 then 1 else 0)

/-- Cross edge mass `v = e(L, H)`. -/
noncomputable def vMass : ℝ :=
  ∑ x : Fin k, ∑ y : Fin k,
    if W.G.Adj x y ∧ W.deg x < 1 / 2 ∧ ¬ (W.deg y < 1 / 2) then W.w x * W.w y else 0

/-- Internal high-side edge mass. -/
noncomputable def wMass : ℝ :=
  W.edgeMass (fun v => if W.deg v < 1 / 2 then 0 else 1)

theorem deg_eq (v : Fin k) : W.deg v = nb W.G W.w v := rfl

theorem edgeMass_eq (F : Fin k → ℝ) : W.edgeMass F = ee W.G (fun v => W.w v * F v) := by
  unfold edgeMass ee nb
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

theorem density_eq : W.density = 2 * ee W.G W.w := by
  unfold density ee
  simp only [deg_eq]; ring

theorem deg_nonneg (v : Fin k) : 0 ≤ W.deg v := nb_nonneg W.G W.w_nonneg v

theorem deg_le_one (v : Fin k) : W.deg v ≤ 1 := (nb_le_mass W.G W.w_nonneg v).trans_eq W.w_sum

/-- The failing hypothesis for a profile `0 ≤ x ≤ w` of mass `1/2`. -/
theorem FailsAt.profile {W : WeightedK4Free k} {t : ℝ} (hF : W.FailsAt t) {x : Fin k → ℝ}
    (h0 : ∀ v, 0 ≤ x v) (h1 : ∀ v, x v ≤ W.w v) (hm : ∑ v, x v = 1 / 2) :
    t ≤ max (ee W.G x) (ee W.G (fun v => W.w v - x v)) := by
  have key : ∀ v, W.w v * (x v / W.w v) = x v := by
    intro v
    rcases (W.w_nonneg v).eq_or_lt with h | h
    · have : x v = 0 := le_antisymm (h ▸ h1 v) (h0 v)
      simp [this]
    · field_simp
  have hb : W.IsBalancedSplit (fun v => x v / W.w v) := by
    refine ⟨fun v => ⟨div_nonneg (h0 v) (W.w_nonneg v), ?_⟩, ?_⟩
    · rcases (W.w_nonneg v).eq_or_lt with h | h
      · simp [← h]
      · exact (div_le_one h).mpr (h1 v)
    · simp only [key]; exact hm
  have h := hF _ hb
  rw [edgeMass_eq, edgeMass_eq] at h
  have e2 : (fun v => W.w v * (1 - x v / W.w v)) = fun v => W.w v - x v := by
    funext v; rw [mul_sub, key, mul_one]
  simpa only [key, e2] using h

/-- Four pairwise adjacent vertices do not exist. -/
theorem no_k4 {a b c d : Fin k} (hab : W.G.Adj a b) (hac : W.G.Adj a c) (had : W.G.Adj a d)
    (hbc : W.G.Adj b c) (hbd : W.G.Adj b d) (hcd : W.G.Adj c d) : False :=
  W.k4Free {a, b, c, d} ⟨by
    simp only [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_insert,
      SimpleGraph.isClique_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ rfl _; exact hcd
    · rintro _ (rfl | rfl) _; exacts [hbc, hbd]
    · rintro _ (rfl | rfl | rfl) _; exacts [hab, hac, had],
    by simp [hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hcd.ne]⟩

/-- Any profile supported in a neighbourhood is triangle-free. -/
theorem triFree_nbhd (y : Fin k) {x : Fin k → ℝ} (hx : ∀ u, x u ≠ 0 → W.G.Adj y u) :
    TriFreeOn W.G x := fun u v z hu hv hz huv huz hvz =>
  W.no_k4 (hx u hu) (hx v hv) (hx z hz) huv huz hvz

end WeightedK4Free

/-- Exact rational identities between the constants. -/
theorem exact_constants_identities :
    4 * cExt = dMin ∧ 8 * cExt = mSparse ∧ (26 : ℚ) / 100 < dMin ∧
    mSparse < mThmLMid ∧ mThmLMid < mThmLHi := by
  norm_num [cExt, dMin, mSparse, mThmLMid, mThmLHi]

end DenseHalfK4Free
