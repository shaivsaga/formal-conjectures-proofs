module

public import H0Region.Part

/-! # Every weighted K4-free graph gives a `State` -/

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DenseHalfK4Free
namespace H0R

theorem ind_nonneg (p : Prop) [Decidable p] : (0:ℝ) ≤ if p then 0 else 1 := by split_ifs <;> norm_num
theorem ind_le_one (p : Prop) [Decidable p] : (if p then (0:ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num

/-- Pairs inside `B`, one order only, make at most half of the square. -/
theorem half_square {k : ℕ} (b : Fin k → ℝ) (hb : ∀ v, 0 ≤ b v) (P : Fin k → Fin k → Prop)
    [∀ x y, Decidable (P x y)] (hP : ∀ x y, P y x → ¬ P x y) :
    ∑ x, b x * ∑ y, (if P y x then b y else 0) ≤ (∑ x, b x) ^ 2 / 2 := by
  have h1 : ∑ x, b x * ∑ y, (if P y x then b y else 0) = ∑ x, b x * ∑ y, (if P x y then b y else 0) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have h2 : ∑ x, b x * ∑ y, (if P y x then b y else 0) + ∑ x, b x * ∑ y, (if P x y then b y else 0)
      ≤ (∑ x, b x) ^ 2 := by
    rw [← Finset.sum_add_distrib, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (hb x)
    by_cases h : P y x
    · simp [h, hP x y h]
    · simp only [h, ite_false, zero_add]; split_ifs; exacts [le_rfl, hb y]
  linarith

/-- Pointwise cost of one deleting vertex of `B`. -/
theorem cost_pt {h m My φ ψ : ℝ} (hm : h / 3 ≤ m) (hm2 : m ≤ 1 / 2) (hh : 1 / 2 < h)
    (hh3 : h ≤ 3 / 4) (hMy : 0 ≤ My)
    (hφ : 2 ≤ φ * (h - 1 / 2)) (hψ : 9 ≤ ψ * (2 * h ^ 2)) :
    min (h - m) My ≤ (h - m) * (m * (φ * My)) ∧ (h / 3 ≤ My → min (h - m) My ≤ (h - m) * (m * (ψ * My))) := by
  have ha : 0 < h - m := by linarith
  have hφ0 : 0 < φ := pos_of_mul_pos_left (by linarith : 0 < φ * (h - 1 / 2)) (by linarith)
  have hψ0 : 0 < ψ := pos_of_mul_pos_left (by linarith : 0 < ψ * (2 * h ^ 2)) (by positivity)
  constructor
  · have h1 : (h - 1 / 2) / 2 ≤ m * (h - m) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hm2),
        mul_nonneg (sub_nonneg.mpr hm2) (sub_nonneg.mpr hh3)]
    have h2 : 1 ≤ φ * (m * (h - m)) := by nlinarith [mul_le_mul_of_nonneg_left h1 hφ0.le]
    calc min (h - m) My ≤ My := min_le_right _ _
      _ ≤ My * (φ * (m * (h - m))) := le_mul_of_one_le_right hMy h2
      _ = _ := by ring
  · intro hMy2
    by_cases hc : m ≤ 2 * h / 3
    · have h1 : 2 * h ^ 2 / 9 ≤ m * (h - m) := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hc)]
      have h2 : 1 ≤ ψ * (m * (h - m)) := by nlinarith [mul_le_mul_of_nonneg_left h1 hψ0.le]
      calc min (h - m) My ≤ My := min_le_right _ _
        _ ≤ My * (ψ * (m * (h - m))) := le_mul_of_one_le_right hMy h2
        _ = _ := by ring
    · push Not at hc
      have h1 : 2 * h ^ 2 / 9 ≤ m * My := by
        have := mul_le_mul hc.le hMy2 (by linarith) (by linarith); linarith
      have h2 : 1 ≤ m * (ψ * My) := by nlinarith [mul_le_mul_of_nonneg_left h1 hψ0.le]
      exact (min_le_left _ _).trans (le_mul_of_one_le_right ha.le h2)

theorem exists_state {k : ℕ} (W : WeightedK4Free k) {q1 js : ℝ} (hjs : 0 ≤ js) (hq : js < q1)
    (hh : 1 / 2 < W.lam - js) (hla : W.lam ≤ 3 / 4) : Nonempty (State W q1 js) := by
  classical
  obtain ⟨J, q, J0, JL, Jq, Zq, hq1, hj, hreg⟩ := choose_J (Lw0 W) (f := nb W.G (Lw W)) q1 hjs
  set j := ∑ v, J v with hjd
  have hj0 : 0 ≤ j := Finset.sum_nonneg fun v _ => J0 v
  have hq0 : 0 ≤ q := by linarith
  let low : Fin k → Prop := fun v => W.deg v < 1 / 2
  let Z : Fin k → ℝ := fun v => Lw W v - J v
  let C : Fin k → ℝ := fun v => J v + Hw W v
  have Z0 : ∀ v, 0 ≤ Z v := fun v => sub_nonneg.mpr (JL v)
  have C0 : ∀ v, 0 ≤ C v := fun v => add_nonneg (J0 v) (Hw0 W v)
  set h := ∑ v, Z v with hhd
  have hhl : h = W.lam - j := by simp only [hhd, Z, Finset.sum_sub_distrib, ← lam_eq]; rw [hjd]
  have hh2 : 1 / 2 < h := by linarith
  have hCsum : ∑ v, C v = 1 - h := by simp only [C, Finset.sum_add_distrib, massH]; rw [hhl]; ring
  set M : Fin k → ℝ := fun x => h - nb W.G Z x with hM
  have M0 : ∀ x, 0 ≤ M x := fun x => sub_nonneg.mpr (nb_le_mass W.G Z0 x)
  have Jlow : ∀ x, J x ≠ 0 → low x := fun x hx => by
    by_contra hc; have : Lw W x = 0 := ite_eq_right hc
    exact hx (le_antisymm (this ▸ JL x) (J0 x))
  have Jhigh : ∀ x, ¬ low x → J x = 0 := fun x hx => by by_contra hc; exact hx (Jlow x hc)
  have Hhigh : ∀ x, Hw W x ≠ 0 → ¬ low x := fun x hx hc => hx (ite_eq_left hc)
  have Hlow : ∀ x, low x → Hw W x = 0 := fun x hx => ite_eq_left hx
  have nbL : ∀ x, nb W.G (Lw W) x = nb W.G Z x + nb W.G J x := fun x => by
    rw [← nb_add]; congr 1; funext v; simp only [Z]; ring
  have nbJ0 : ∀ x, 0 ≤ nb W.G J x := nb_nonneg W.G J0
  have nbH0 : ∀ x, 0 ≤ nb W.G (Hw W) x := nb_nonneg W.G (Hw0 W)
  -- hub degree of the vertices of `J` and of the high vertices
  have nJ : ∀ x, J x ≠ 0 → q - j ≤ nb W.G Z x := fun x hx => by
    have h1 := Jq x hx; rw [nbL] at h1
    have h2 := nb_le_mass W.G J0 x; linarith
  have nH : ∀ x, Hw W x ≠ 0 → h - 1 / 2 ≤ nb W.G Z x := fun x hx => by
    have h1 : 1 / 2 ≤ W.deg x := not_lt.mp (Hhigh x hx)
    have h2 := nb_le_mass W.G C0 x
    have h3 : W.deg x = nb W.G Z x + nb W.G C x := by
      rw [deg_split, nbL, show nb W.G C x = nb W.G J x + nb W.G (Hw W) x from nb_add W.G J (Hw W) x]; ring
    rw [hCsum] at h2; linarith
  -- witnesses
  have wit1 : ∀ x, ∃ z, J x ≠ 0 → W.G.Adj x z ∧ nb W.G Z x * ∑ y, loc W.G (Hw W) x y * (if W.G.Adj z y then 0 else 1)
      ≤ ∑ y, loc W.G (Hw W) x y * min (nb W.G Z x) (M y) := fun x => by
    by_cases hx : J x = 0
    · exact ⟨x, fun h => absurd hx h⟩
    · obtain ⟨z, h1, h2⟩ := exists_wit W.G Z0 (loc_nonneg W.G (Hw0 W) x) x (by have := nJ x hx; linarith)
      exact ⟨z, fun _ => ⟨h1, h2⟩⟩
  have wit2 : ∀ x, ∃ z, Hw W x ≠ 0 → W.G.Adj x z ∧
      nb W.G Z x * ∑ y, (if pre M y x then Hw W y else 0) * (if W.G.Adj z y then 0 else 1)
      ≤ ∑ y, (if pre M y x then Hw W y else 0) * min (nb W.G Z x) (M y) := fun x => by
    by_cases hx : Hw W x = 0
    · exact ⟨x, fun h => absurd hx h⟩
    · obtain ⟨z, h1, h2⟩ := exists_wit W.G Z0 (f := fun y => if pre M y x then Hw W y else 0)
        (fun y => by split_ifs; exacts [Hw0 W y, le_rfl]) x (by have := nH x hx; linarith)
      exact ⟨z, fun _ => ⟨h1, h2⟩⟩
  choose w1 hw1 using wit1
  choose w2 hw2 using wit2
  have Cl : ∀ x, C x ≠ 0 → low x → J x ≠ 0 := fun x hx hl => by simpa [C, Hlow x hl] using hx
  have Ch : ∀ x, C x ≠ 0 → ¬ low x → Hw W x ≠ 0 := fun x hx hl => by simpa [C, Jhigh x hl] using hx
  let S : Cut W :=
    { R := ring' W low h M w1 w2
      dec := fun _ _ => Classical.propDecidable _
      le := fun _ _ h => h.1
      C := C
      Z := Z
      C0 := C0
      Z0 := Z0
      sum := fun v => by simp only [C, Z]; rw [← LH W v]; ring
      tri := ring_tri low Z Z0 C w1 w2 (fun x hx hl => (hw1 x (Cl x hx hl)).1) (fun x hx hl => (hw2 x (Ch x hx hl)).1) }
  have hSh : S.h = h := rfl
  have hSM : ∀ x, S.M x = M x := fun x => rfl
  let inB : Fin k → Prop := fun x => h / 3 ≤ M x
  let DJ := ∑ x, J x * M x
  let DB := ∑ x, if inB x then Hw W x * M x else 0
  let DS := ∑ x, if inB x then 0 else Hw W x * M x
  have hDSB : DS + DB = ∑ x, Hw W x * M x := by
    simp only [DS, DB, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  let c1 : Fin k → ℝ := fun x => ∑ y, loc W.G (Hw W) x y * (if W.G.Adj (w1 x) y then 0 else 1)
  let c2 : Fin k → ℝ := fun x => ∑ y, (if pre M y x then Hw W y else 0) * (if W.G.Adj (w2 x) y then 0 else 1)
  have c10 : ∀ x, 0 ≤ c1 x := fun x => Finset.sum_nonneg fun y _ =>
    mul_nonneg (loc_nonneg W.G (Hw0 W) x y) (ind_nonneg _)
  have c20 : ∀ x, 0 ≤ c2 x := fun x => Finset.sum_nonneg fun y _ =>
    mul_nonneg (by split_ifs; exacts [Hw0 W y, le_rfl]) (ind_nonneg _)
  have hN : cr W.G J Z = ∑ x, J x * nb W.G Z x := rfl
  have hc1a : ∀ x, J x ≠ 0 → nb W.G Z x * c1 x ≤ DS + DB := fun x hx => by
    refine (hw1 x hx).2.trans ?_
    rw [hDSB]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 : loc W.G (Hw W) x y ≤ Hw W y := by unfold loc; split_ifs; exacts [le_rfl, Hw0 W y]
    exact mul_le_mul h1 (min_le_right _ _) (le_min (nb_nonneg W.G Z0 x) (M0 y)) (Hw0 W y)
  have hc1b : ∀ x, J x ≠ 0 → c1 x ≤ 1 / 2 - nb W.G Z x := fun x hx => by
    have h1 : c1 x ≤ nb W.G (Hw W) x := by
      rw [← loc_mass]
      exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (loc_nonneg W.G (Hw0 W) x y) (ind_le_one _)
    have h2 : W.deg x < 1 / 2 := Jlow x hx
    rw [deg_split, nbL] at h2; have := nbJ0 x; linarith
  -- volume of `J`
  have hJvol : cr W.G J Z + 2 * ee W.G J + cr W.G J (Hw W) ≤ j / 2 := by
    have h1 : cr W.G J Z + 2 * ee W.G J + cr W.G J (Hw W) = ∑ x, J x * W.deg x := by
      rw [← ee_self]; unfold cr; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [deg_split, nbL]; ring
    rw [h1, hjd, Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : J x = 0
    · simp [hx]
    · have : W.deg x < 1 / 2 := Jlow x hx
      have := mul_le_mul_of_nonneg_left this.le (J0 x); linarith
  have hE : S.E = ee W.G Z := rfl
  refine ⟨{ S := S, q := q, j := j, N := cr W.G J Z, eJ := ee W.G J, DS := DS, DB := DB, DJ := DJ,
            dJ := ∑ x, J x * c1 x, dH := ∑ x, if inB x then Hw W x * c2 x else 0,
            RS := ∑ x, if inB x then 0 else Hw W x * S.r0 x, RB := ∑ x, if inB x then Hw W x * S.r0 x else 0,
            RJ := ∑ x, J x * S.r0 x, hq1 := hq1, j0 := hj0, hj := hj, hreg := hreg, hh := hhl,
            N0 := cr_nonneg W.G J0 Z0, eJ0 := ee_nonneg W.G J0,
            DS0 := ?_, DB0 := ?_, hD := ?_, hDJ := ?_, hN := ?_, hN2 := ?_, hX := ?_, heJ := turan W J J0, hDH := ?_, hu := ?_,
            hE2 := ?_, dJ1 := ?_, dJ2 := ?_, dJ3 := ?_, dH1 := ?_, hR := ?_, hr := ?_, RS1 := ?_, RB1 := ?_, RB2 := ?_,
            RJ1 := ?_, RJ2 := ?_ }⟩
  · exact Finset.sum_nonneg fun x _ => by split_ifs; exacts [le_rfl, mul_nonneg (Hw0 W x) (M0 x)]
  · exact Finset.sum_nonneg fun x _ => by split_ifs; exacts [mul_nonneg (Hw0 W x) (M0 x), le_rfl]
  · change ∑ x, C x * M x = _
    rw [hDSB, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by simp only [C]; ring
  · change ∑ x, J x * M x = j * h - _
    rw [hN, hjd, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp only [hM]; ring
  · have h1 := ee_nonneg W.G J0; have h2 := cr_nonneg W.G J0 (Hw0 W); linarith
  · have h2 := cr_nonneg W.G J0 (Hw0 W); linarith
  · rw [hjd, Finset.mul_sum, ← ee_self]; unfold cr; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : J x = 0
    · simp [hx]
    · have := mul_le_mul_of_nonneg_left (Jq x hx) (J0 x); rw [nbL] at this; linarith
  · have h1 : ∑ x, Hw W x * M x = h * (1 - W.lam) - cr W.G (Hw W) Z := by
      rw [← massH, Finset.mul_sum]; unfold cr; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [hM]; ring
    have h2 : W.vMass = cr W.G Z (Hw W) + cr W.G J (Hw W) := by
      rw [v_eq, ← cr_add_left]; congr 1; funext v; simp only [Z]; ring
    rw [hDSB, h1, h2, cr_comm W.G (Hw W) Z, hhl]
    linarith
  · have : Lw W = fun v => Z v + J v := by funext v; simp only [Z]; ring
    rw [u_eq, this, ee_add', hE, cr_comm W.G Z J]; ring
  · -- deleted edge mass
    have key : ∀ x y, C x * (if W.G.Adj x y then C y else 0) - C x * (if S.R.Adj x y then C y else 0)
        ≤ J x * (if W.G.Adj x y then J y else 0)
          + J x * (loc W.G (Hw W) x y * (if W.G.Adj (w1 x) y then 0 else 1))
          + J y * (loc W.G (Hw W) y x * (if W.G.Adj (w1 y) x then 0 else 1))
          + (if inB x then Hw W x * ((if pre M y x then Hw W y else 0) * (if W.G.Adj (w2 x) y then 0 else 1)) else 0)
          + (if inB y then Hw W y * ((if pre M x y then Hw W x else 0) * (if W.G.Adj (w2 y) x then 0 else 1)) else 0) := by
      intro x y
      have t1 : 0 ≤ J x * (if W.G.Adj x y then J y else 0) :=
        mul_nonneg (J0 x) (by split_ifs; exacts [J0 y, le_rfl])
      have t2 : ∀ x y, 0 ≤ J x * (loc W.G (Hw W) x y * (if W.G.Adj (w1 x) y then 0 else 1)) := fun x y =>
        mul_nonneg (J0 x) (mul_nonneg (loc_nonneg W.G (Hw0 W) x y) (ind_nonneg _))
      have t3 : ∀ x y, 0 ≤ (if inB x then Hw W x * ((if pre M y x then Hw W y else 0)
          * (if W.G.Adj (w2 x) y then 0 else 1)) else 0) := fun x y => by
        split_ifs
        all_goals first
          | exact le_rfl
          | exact mul_nonneg (Hw0 W x) (mul_nonneg (Hw0 W y) (by norm_num))
          | exact mul_nonneg (Hw0 W x) (mul_nonneg le_rfl (by norm_num))
      have s1 := t2 x y; have s2 := t2 y x; have s3 := t3 x y; have s4 := t3 y x
      by_cases hG : W.G.Adj x y
      swap
      · have hR : ¬ S.R.Adj x y := fun h => hG h.1
        simp only [hG, hR, ite_false, mul_zero, sub_self] at *; linarith
      by_cases hR : S.R.Adj x y
      · simp only [hG, hR, ite_true, sub_self] at *; linarith
      have hdel : del W low h M w1 w2 x y ∨ del W low h M w1 w2 y x := by
        by_contra hc; push Not at hc; exact hR ⟨hG, hc.1, hc.2⟩
      -- one deletion rule at a time
      have rule : ∀ x y, W.G.Adj x y → del W low h M w1 w2 x y → C x * C y
          ≤ J x * (if W.G.Adj x y then J y else 0) + J x * (loc W.G (Hw W) x y * (if W.G.Adj (w1 x) y then 0 else 1))
          + (if inB x then Hw W x * ((if pre M y x then Hw W y else 0) * (if W.G.Adj (w2 x) y then 0 else 1)) else 0) := by
        intro x y hG hd
        have u1 := t2 x y; have u2 := t3 x y
        have u0 : 0 ≤ J x * (if W.G.Adj x y then J y else 0) :=
          mul_nonneg (J0 x) (by rw [ite_eq_left hG]; exact J0 y)
        rcases hd with ⟨lx, ly⟩ | ⟨lx, ly, hn⟩ | ⟨lx, ly, hB, hp, hn⟩
        · have : C x * C y = J x * (if W.G.Adj x y then J y else 0) := by simp [C, Hlow x lx, Hlow y ly, hG]
          linarith
        · have : C x * C y = J x * (loc W.G (Hw W) x y * (if W.G.Adj (w1 x) y then 0 else 1)) := by
            simp [C, Hlow x lx, Jhigh y ly, hn, loc, hG]
          linarith
        · have : C x * C y = (if inB x then Hw W x * ((if pre M y x then Hw W y else 0)
              * (if W.G.Adj (w2 x) y then 0 else 1)) else 0) := by
            have hB' : inB x := hB
            simp [C, Jhigh x lx, Jhigh y ly, hn, hB', hp]
          linarith
      have a1 : (if W.G.Adj x y then C y else 0) = C y := ite_eq_left hG
      rw [a1, ite_eq_right hR, mul_zero, sub_zero]
      rcases hdel with hd | hd
      · have := rule x y hG hd; linarith
      · have := rule y x hG.symm hd
        have e1 : C x * C y = C y * C x := mul_comm _ _
        have e2 : J x * (if W.G.Adj x y then J y else 0) = J y * (if W.G.Adj y x then J x else 0) := by
          rw [ite_eq_left hG, ite_eq_left hG.symm]; ring
        linarith
    have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => key x y
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
    have e1 : ∑ x, ∑ y, C x * (if W.G.Adj x y then C y else 0) = 2 * ee W.G C := by
      unfold ee nb; simp only [Finset.mul_sum]; ring_nf
    have e2 : ∑ x, ∑ y, C x * (if S.R.Adj x y then C y else 0) = 2 * ee S.R C := by
      unfold ee nb; simp only [Finset.mul_sum]; ring_nf
    have e3 : ∑ x, ∑ y, J x * (if W.G.Adj x y then J y else 0) = 2 * ee W.G J := by
      unfold ee nb; simp only [Finset.mul_sum]; ring_nf
    have e4 : ∑ x, ∑ y, J x * (loc W.G (Hw W) x y * (if W.G.Adj (w1 x) y then 0 else 1)) = ∑ x, J x * c1 x := by
      simp only [c1, Finset.mul_sum]
    have e5 : ∑ x, ∑ y, J y * (loc W.G (Hw W) y x * (if W.G.Adj (w1 y) x then 0 else 1)) = ∑ x, J x * c1 x := by
      rw [Finset.sum_comm, e4]
    have e6 : ∑ x, ∑ y, (if inB x then Hw W x * ((if pre M y x then Hw W y else 0)
        * (if W.G.Adj (w2 x) y then 0 else 1)) else 0) = ∑ x, if inB x then Hw W x * c2 x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · simp only [c2, Finset.mul_sum]
      · simp
    have e7 : ∑ x, ∑ y, (if inB y then Hw W y * ((if pre M x y then Hw W x else 0)
        * (if W.G.Adj (w2 y) x then 0 else 1)) else 0) = ∑ x, if inB x then Hw W x * c2 x else 0 := by
      rw [Finset.sum_comm, e6]
    rw [e1, e2, e3, e4, e5, e6, e7] at hs
    change ee W.G C - ee S.R C ≤ _
    linarith
  · rw [Finset.mul_sum, hjd, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : J x = 0
    · simp [hx]
    · have h1 := hc1a x hx
      have h2 : (q - j) * c1 x ≤ nb W.G Z x * c1 x :=
        mul_le_mul_of_nonneg_right (by have := nJ x hx; linarith) (c10 x)
      have := mul_le_mul_of_nonneg_left (h2.trans h1) (J0 x); linarith
  · rw [hN, hjd, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : J x = 0
    · simp [hx]
    · have := mul_le_mul_of_nonneg_left (hc1b x hx) (J0 x); linarith
  · intro ρ hρ
    simp only [DJ, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : J x = 0
    · simp [hx]
    · have h1 : nb W.G Z x ≤ 1 / 2 := by have := hc1b x hx; have := c10 x; linarith
      have := hρ (nb W.G Z x) (by have := nJ x hx; linarith) h1 (c1 x) (hc1a x hx) (hc1b x hx)
      have := mul_le_mul_of_nonneg_left this (J0 x)
      have e : S.h - nb W.G Z x = M x := rfl
      rw [e] at this; linarith
  · intro φ ψ hφ hψ
    let b : Fin k → ℝ := fun x => if inB x then Hw W x * M x else 0
    have hb0 : ∀ x, 0 ≤ b x := fun x => by simp only [b]; split_ifs; exacts [mul_nonneg (Hw0 W x) (M0 x), le_rfl]
    have hψ0 : 0 ≤ ψ := by
      by_contra hc; push Not at hc
      have : ψ * (2 * S.h ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (by positivity)
      linarith
    have hpt : ∀ x, (if inB x then Hw W x * c2 x else 0)
        ≤ φ * (b x * DS) + ψ * (b x * ∑ y, if pre M y x then b y else 0) := by
      intro x
      by_cases hB : inB x
      swap
      · simp [b, hB]
      by_cases hx : Hw W x = 0
      · simp [b, hx]
      have hm2 : M x ≤ 1 / 2 := by have := nH x hx; simp only [hM]; linarith
      have ha : nb W.G Z x = h - M x := by simp only [hM]; ring
      have hapos : 0 < h - M x := by linarith
      have h1 := (hw2 x hx).2
      rw [ha] at h1
      have h2 : ∑ y, (if pre M y x then Hw W y else 0) * min (h - M x) (M y)
          ≤ (h - M x) * (M x * (φ * DS + ψ * ∑ y, if pre M y x then b y else 0)) := by
        have e : (h - M x) * (M x * (φ * DS + ψ * ∑ y, if pre M y x then b y else 0))
            = ∑ y, ((h - M x) * (M x * (φ * (if inB y then 0 else Hw W y * M y)))
              + (h - M x) * (M x * (ψ * (if pre M y x then b y else 0)))) := by
          simp only [DS, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        rw [e]
        refine Finset.sum_le_sum fun y _ => ?_
        obtain ⟨g1, g2⟩ := cost_pt (φ := φ) (ψ := ψ) hB hm2 hh2 (by linarith) (M0 y) hφ hψ
        have hφ0 : 0 ≤ φ := by
          by_contra hc; push Not at hc
          have h9 : φ * (S.h - 1 / 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (by rw [hSh]; linarith)
          linarith
        have p1 : 0 ≤ (h - M x) * (M x * (φ * (if inB y then 0 else Hw W y * M y))) :=
          mul_nonneg hapos.le (mul_nonneg (M0 x) (mul_nonneg hφ0
            (by split_ifs; exacts [le_rfl, mul_nonneg (Hw0 W y) (M0 y)])))
        have p2 : 0 ≤ (h - M x) * (M x * (ψ * (if pre M y x then b y else 0))) :=
          mul_nonneg hapos.le (mul_nonneg (M0 x) (mul_nonneg hψ0 (by split_ifs; exacts [hb0 y, le_rfl])))
        by_cases hp : pre M y x
        swap
        · rw [ite_eq_right hp, zero_mul]; exact add_nonneg p1 p2
        rw [ite_eq_left hp]
        by_cases hy : inB y
        · have := mul_le_mul_of_nonneg_left (g2 hy) (Hw0 W y)
          simp only [hp, ite_true, b, hy] at p2 ⊢
          have e2 : Hw W y * ((h - M x) * (M x * (ψ * M y))) = (h - M x) * (M x * (ψ * (Hw W y * M y))) := by ring
          rw [e2] at this; linarith
        · have := mul_le_mul_of_nonneg_left g1 (Hw0 W y)
          simp only [hy, ite_false] at p1 ⊢
          have e2 : Hw W y * ((h - M x) * (M x * (φ * M y))) = (h - M x) * (M x * (φ * (Hw W y * M y))) := by ring
          rw [e2] at this; linarith
      have h3 : c2 x ≤ M x * (φ * DS + ψ * ∑ y, if pre M y x then b y else 0) :=
        le_of_mul_le_mul_left (h1.trans h2) hapos
      have h4 := mul_le_mul_of_nonneg_left h3 (Hw0 W x)
      have h5 : b x = Hw W x * M x := by simp only [b, hB, ite_true]
      rw [ite_eq_left hB, h5]; linarith
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at h1
    have h2 := half_square b hb0 (fun y x => pre M y x) fun x y h => pre_asymm h
    have h3 := mul_le_mul_of_nonneg_left h2 hψ0
    have h4 : DB = ∑ x, b x := rfl
    rw [h4]; linarith
  · change ∑ x, C x * S.r0 x = _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by simp only [C]; split_ifs <;> ring
  · intro x
    have : 2 * S.E = ∑ z, Z z * nb W.G Z z := by rw [hE]; unfold ee; ring
    rw [this]
    exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (mul_nonneg (Z0 z) (nb_nonneg W.G Z0 z)) (ind_le_one _)
  all_goals
    have r00 : ∀ x, 0 ≤ S.r0 x := fun x => Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (Z0 z) (nb_nonneg W.G Z0 z)) (ind_nonneg _)
    have rq : ∀ x, S.r0 x ≤ q * M x := fun x => by
      have e : q * M x = ∑ z, q * (Z z - if W.G.Adj x z then Z z else 0) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]; rfl
      rw [e]
      refine Finset.sum_le_sum fun z _ => ?_
      have hz : Z z * nb W.G Z z ≤ q * Z z := by
        by_cases h0 : Z z = 0
        · simp [h0]
        · have h1 := Zq z h0; rw [nbL] at h1
          have h2 := nbJ0 z
          have := mul_le_mul_of_nonneg_left (by linarith : nb W.G Z z ≤ q) (Z0 z); linarith
      change Z z * nb W.G Z z * _ ≤ _
      by_cases h : W.G.Adj x z
      · simp [h, h.symm]
      · have h' : ¬ W.G.Adj z x := fun q => h q.symm
        simpa [h, h'] using hz
    have r2 : ∀ x, S.r0 x ≤ 2 * S.E := fun x => by
      have : 2 * S.E = ∑ z, Z z * nb W.G Z z := by rw [hE]; unfold ee; ring
      rw [this]
      exact Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (mul_nonneg (Z0 z) (nb_nonneg W.G Z0 z)) (ind_le_one _)
  · simp only [DS, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · simp
    · have := mul_le_mul_of_nonneg_left (rq x) (Hw0 W x); linarith
  · simp only [DB, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · have := mul_le_mul_of_nonneg_left (rq x) (Hw0 W x); linarith
    · simp
  · simp only [DB, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hB
    · have hB' : h ≤ 3 * M x := by have : h / 3 ≤ M x := hB; linarith
      have h1 : S.r0 x * h ≤ 2 * S.E * (3 * M x) := mul_le_mul (r2 x) hB' (by linarith) ((r00 x).trans (r2 x))
      have := mul_le_mul_of_nonneg_left h1 (Hw0 W x)
      rw [hSh]; linarith
    · simp
  · simp only [DJ, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by have := mul_le_mul_of_nonneg_left (rq x) (J0 x); linarith
  · rw [hjd, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by have := mul_le_mul_of_nonneg_left (r2 x) (J0 x); linarith

end H0R
end DenseHalfK4Free
