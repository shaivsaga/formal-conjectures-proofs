module

public import H0Region.Choice
public import H0Region.T1b

/-! # The partition of a weighted K4-free graph and its bookkeeping -/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DenseHalfK4Free
namespace H0R

open Classical in
/-- Everything the scalar argument needs to know about one graph. -/
structure State {k : ℕ} (W : WeightedK4Free k) (q1 js : ℝ) where
  S : Cut W
  (q j N eJ DS DB DJ dJ dH RS RB RJ : ℝ)
  hq1 : q1 ≤ q
  j0 : 0 ≤ j
  hj : j ≤ js
  hreg : q = q1 ∨ j = js
  hh : S.h = W.lam - j
  N0 : 0 ≤ N
  eJ0 : 0 ≤ eJ
  DS0 : 0 ≤ DS
  DB0 : 0 ≤ DB
  hD : S.D = DS + DB + DJ
  hDJ : DJ = j * S.h - N
  hN : N ≤ j / 2
  hN2 : N + 2 * eJ ≤ j / 2
  hX : q * j ≤ N + 2 * eJ
  heJ : eJ ≤ j ^ 2 / 3
  hDH : DS + DB + N + 2 * eJ ≤ W.lam * (1 - W.lam) - W.vMass + (W.lam - 1 / 2) * j
  hu : S.E + N + eJ = W.uMass
  hE2 : S.E2 ≤ eJ + dJ + dH
  dJ1 : (q - j) * dJ ≤ j * (DS + DB)
  dJ2 : dJ ≤ j / 2 - N
  dJ3 : ∀ ρ, (∀ n, q - j ≤ n → n ≤ 1 / 2 → ∀ m, n * m ≤ DS + DB → m ≤ 1 / 2 - n → m ≤ ρ * (S.h - n)) → dJ ≤ ρ * DJ
  dH1 : ∀ φ ψ, 2 ≤ φ * (S.h - 1 / 2) → 9 ≤ ψ * (2 * S.h ^ 2) → dH ≤ φ * (DS * DB) + ψ / 2 * DB ^ 2
  hR : ∑ x, S.C x * S.r0 x = RS + RB + RJ
  hr : ∀ x, S.r0 x ≤ 2 * S.E
  RS1 : RS ≤ q * DS
  RB1 : RB ≤ q * DB
  RB2 : RB * S.h ≤ 6 * S.E * DB
  RJ1 : RJ ≤ q * DJ
  RJ2 : RJ ≤ 2 * S.E * j

section
variable {k : ℕ} (W : WeightedK4Free k)

/-- Low profile. -/
noncomputable def Lw (v : Fin k) : ℝ := if W.deg v < 1 / 2 then W.w v else 0
/-- High profile. -/
noncomputable def Hw (v : Fin k) : ℝ := if W.deg v < 1 / 2 then 0 else W.w v

theorem Lw0 (v : Fin k) : 0 ≤ Lw W v := by unfold Lw; split_ifs; exacts [W.w_nonneg v, le_rfl]
theorem Hw0 (v : Fin k) : 0 ≤ Hw W v := by unfold Hw; split_ifs; exacts [le_rfl, W.w_nonneg v]
theorem LH (v : Fin k) : Lw W v + Hw W v = W.w v := by unfold Lw Hw; split_ifs <;> simp
theorem lam_eq : W.lam = ∑ v, Lw W v := rfl
theorem massH : ∑ v, Hw W v = 1 - W.lam := by
  have : ∑ v, (Lw W v + Hw W v) = 1 := (Finset.sum_congr rfl fun v _ => LH W v).trans W.w_sum
  rw [Finset.sum_add_distrib, ← lam_eq] at this; linarith
theorem u_eq : W.uMass = ee W.G (Lw W) := by
  unfold WeightedK4Free.uMass; rw [W.edgeMass_eq]; congr 1; funext v; unfold Lw; split_ifs <;> simp
theorem v_eq : W.vMass = cr W.G (Lw W) (Hw W) := by
  unfold WeightedK4Free.vMass cr nb
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold Lw Hw
  by_cases h1 : W.G.Adj x y <;> by_cases h2 : W.deg x < 1 / 2 <;> by_cases h3 : W.deg y < 1 / 2 <;>
    simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and, ite_true,
      ite_false, mul_zero, zero_mul]
theorem deg_split (v : Fin k) : W.deg v = nb W.G (Lw W) v + nb W.G (Hw W) v := by
  rw [W.deg_eq, ← nb_add]; congr 1; funext u; exact (LH W u).symm

/-- Weighted Turán bound for a profile below `w`: edge mass at most a third of the square. -/
theorem turan (x : Fin k → ℝ) (hx : ∀ v, 0 ≤ x v) :
    ee W.G x ≤ (∑ v, x v) ^ 2 / 3 := by
  set t := ∑ v, x v with ht
  set e := ee W.G x with he
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun v _ => hx v
  have h2e : ∑ v, x v * nb W.G x v = 2 * e := by rw [he]; unfold ee; ring
  -- Mantel inside each neighbourhood
  have hm : ∀ u, ee W.G (loc W.G x u) ≤ nb W.G x u ^ 2 / 4 := fun u =>
    mantel W.G (loc_nonneg W.G hx u) (W.triFree_nbhd u fun v hv => (loc_adj W.G hv).1)
  -- volume of a neighbourhood is at most `e` plus its inner edge mass
  have hv : ∀ u, cr W.G (loc W.G x u) x ≤ e + ee W.G (loc W.G x u) := by
    intro u
    have h1 : x = fun v => loc W.G x u v + (x v - loc W.G x u v) := by funext v; ring
    have hr : ∀ v, 0 ≤ x v - loc W.G x u v := fun v => by unfold loc; split_ifs <;> simp [hx v]
    have h2 : e = ee W.G (fun v => loc W.G x u v + (x v - loc W.G x u v)) := by rw [← h1]
    have h3 : cr W.G (loc W.G x u) x = cr W.G (loc W.G x u) (fun v => loc W.G x u v + (x v - loc W.G x u v)) := by
      rw [← h1]
    rw [ee_add'] at h2; rw [cr_add_right, ee_self] at h3
    have := ee_nonneg W.G hr
    linarith
  have hsum : ∑ u, x u * cr W.G (loc W.G x u) x = ∑ u, x u * nb W.G x u ^ 2 := by
    simp only [cr_loc]
    rw [pair_comm]; exact Finset.sum_congr rfl fun u _ => by ring
  have h4 : ∑ u, x u * nb W.G x u ^ 2 ≤ e * t + (∑ u, x u * nb W.G x u ^ 2) / 4 := by
    nth_rw 1 [← hsum]
    rw [ht, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have := mul_le_mul_of_nonneg_left ((hv u).trans (add_le_add_right (hm u) e)) (hx u)
    linarith
  have h5 := cauchy hx (nb W.G x)
  rw [h2e, ← ht] at h5
  have he0 : 0 ≤ e := ee_nonneg W.G hx
  have h6 : 3 * e ^ 2 ≤ t ^ 2 * e := by nlinarith [mul_le_mul_of_nonneg_left h4 ht0]
  rcases he0.eq_or_lt with h | h
  · rw [← h]; positivity
  · have : 3 * e ≤ t ^ 2 := by
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_right hc h; nlinarith
    linarith

end

section
variable {k : ℕ} {W : WeightedK4Free k}

/-- `y` comes before `x` in the order by missing hub mass. -/
def pre (M : Fin k → ℝ) (y x : Fin k) : Prop := M y < M x ∨ (M y = M x ∧ y < x)

theorem pre_asymm {M : Fin k → ℝ} {x y : Fin k} (h : pre M y x) : ¬ pre M x y := by
  unfold pre at *; rcases h with h | ⟨h1, h2⟩
  · rintro (h' | ⟨h', _⟩) <;> linarith
  · rintro (h' | ⟨_, h'⟩)
    · linarith
    · exact absurd h2 (not_lt.mpr h'.le)
theorem pre_le {M : Fin k → ℝ} {x y : Fin k} (h : pre M y x) : M y ≤ M x := by
  rcases h with h | h; exacts [h.le, h.1.le]
theorem pre_total {M : Fin k → ℝ} {x y : Fin k} (h : x ≠ y) : pre M x y ∨ pre M y x := by
  unfold pre
  rcases lt_trichotomy (M x) (M y) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_gt_of_ne h with h2 | h2
    exacts [Or.inl (Or.inr ⟨h1, h2⟩), Or.inr (Or.inr ⟨h1.symm, h2⟩)]
  · exact Or.inr (Or.inl h1)
theorem pre_trans {M : Fin k → ℝ} {x y z : Fin k} (h1 : pre M x y) (h2 : pre M y z) : pre M x z := by
  unfold pre at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

/-- `x` deletes its ring edge to `y`. `low` marks the vertices of `J`, `w1`, `w2` are the hub witnesses. -/
def del (W : WeightedK4Free k) (low : Fin k → Prop) (h : ℝ) (M : Fin k → ℝ) (w1 w2 : Fin k → Fin k) (x y : Fin k) : Prop :=
  (low x ∧ low y) ∨ (low x ∧ ¬ low y ∧ ¬ W.G.Adj (w1 x) y) ∨
    (¬ low x ∧ ¬ low y ∧ h / 3 ≤ M x ∧ pre M y x ∧ ¬ W.G.Adj (w2 x) y)

/-- What is left of the ring after the deletions. -/
def ring' (W : WeightedK4Free k) (low : Fin k → Prop) (h : ℝ) (M : Fin k → ℝ) (w1 w2 : Fin k → Fin k) :
    SimpleGraph (Fin k) where
  Adj x y := W.G.Adj x y ∧ ¬ del W low h M w1 w2 x y ∧ ¬ del W low h M w1 w2 y x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => W.G.loopless.irrefl _ h.1⟩

theorem ring_tri (low : Fin k → Prop) (Z : Fin k → ℝ) (hZ : ∀ v, 0 ≤ Z v) (C : Fin k → ℝ) (w1 w2 : Fin k → Fin k)
    (hw1 : ∀ x, C x ≠ 0 → low x → W.G.Adj x (w1 x)) (hw2 : ∀ x, C x ≠ 0 → ¬ low x → W.G.Adj x (w2 x)) :
    TriFreeOn (ring' W low (∑ v, Z v) (fun x => ∑ v, Z v - nb W.G Z x) w1 w2) C := by
  set h := ∑ v, Z v with hh
  set M : Fin k → ℝ := fun x => h - nb W.G Z x with hM
  -- one low vertex
  have one : ∀ a b d, C a ≠ 0 → low a → ¬ low b → ¬ low d → (ring' W low h M w1 w2).Adj a b →
      (ring' W low h M w1 w2).Adj a d → (ring' W low h M w1 w2).Adj b d → False := by
    intro a b d ha la lb ld hab had hbd
    have h1 : W.G.Adj (w1 a) b := by
      by_contra hc; exact hab.2.1 (Or.inr (Or.inl ⟨la, lb, hc⟩))
    have h2 : W.G.Adj (w1 a) d := by
      by_contra hc; exact had.2.1 (Or.inr (Or.inl ⟨la, ld, hc⟩))
    exact W.no_k4 (hw1 a ha la) hab.1 had.1 h1 h2 hbd.1
  -- no low vertex, `a` last
  have none : ∀ a b d, C a ≠ 0 → ¬ low a → ¬ low b → ¬ low d → (ring' W low h M w1 w2).Adj a b →
      (ring' W low h M w1 w2).Adj a d → (ring' W low h M w1 w2).Adj b d → pre M b a → pre M d a → False := by
    intro a b d ha la lb ld hab had hbd pb pd
    have hMa : h / 3 ≤ M a := by
      have : h ≤ M a + M b + M d := by
        have : ∑ v, Z v ≤ ∑ v, ((Z v - if W.G.Adj a v then Z v else 0) + (Z v - if W.G.Adj b v then Z v else 0)
            + (Z v - if W.G.Adj d v then Z v else 0)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases h1 : W.G.Adj a v <;> by_cases h2 : W.G.Adj b v <;> by_cases h3 : W.G.Adj d v
          · exact (W.no_k4 hab.1 had.1 h1 hbd.1 h2 h3).elim
          all_goals simp [h1, h2, h3, hZ v]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
        simp only [hM, nb]; exact this
      have := pre_le pb; have := pre_le pd; linarith
    have h1 : W.G.Adj (w2 a) b := by
      by_contra hc; exact hab.2.1 (Or.inr (Or.inr ⟨la, lb, hMa, pb, hc⟩))
    have h2 : W.G.Adj (w2 a) d := by
      by_contra hc; exact had.2.1 (Or.inr (Or.inr ⟨la, ld, hMa, pd, hc⟩))
    exact W.no_k4 (hw2 a ha la) hab.1 had.1 h1 h2 hbd.1
  intro a b d ha hb hd hab had hbd
  by_cases la : low a
  · by_cases lb : low b
    · exact hab.2.1 (Or.inl ⟨la, lb⟩)
    by_cases ld : low d
    · exact had.2.1 (Or.inl ⟨la, ld⟩)
    exact one a b d ha la lb ld hab had hbd
  by_cases lb : low b
  · by_cases ld : low d
    · exact hbd.2.1 (Or.inl ⟨lb, ld⟩)
    exact one b a d hb lb la ld hab.symm hbd had
  by_cases ld : low d
  · exact one d a b hd ld la lb had.symm hbd.symm hab
  rcases pre_total (M := M) hab.1.ne with p1 | p1
  · rcases pre_total (M := M) hbd.1.ne with p2 | p2
    · exact none d a b hd ld la lb had.symm hbd.symm hab (pre_trans p1 p2) p2
    · exact none b a d hb lb la ld hab.symm hbd had p1 p2
  · rcases pre_total (M := M) had.1.ne with p2 | p2
    · exact none d a b hd ld la lb had.symm hbd.symm hab p2 (pre_trans p1 p2)
    · exact none a b d ha la lb ld hab had hbd p1 p2

end
end H0R
end DenseHalfK4Free
