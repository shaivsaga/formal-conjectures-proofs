module

public import DHK4.Shoulder.Flo3

/-! A sharper bound for the mean inner degree: if `d(I) ≤ i² + V + π i` with `π < 0` for every
independent low `I` of mass `i`, then `Σ_J d_J² ≤ Σ_J d_J d_L` forces `mean ≤ V / (-π)`. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

theorem inner_average4 (y : Fin k) (V π r : ℝ) (hπ : π < 0) (hrV : V ≤ -π * r)
    (haff : ∀ u, W.G.Adj y u → W.deg u < 1 / 2 →
      nb W.G (fun z => nbL W y z * degL W z) u ≤
        nb W.G (nbL W y) u ^ 2 + V + π * nb W.G (nbL W y) u) :
    ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ r * degL W y := by
  set J := nbL W y with hJ
  set E := ∑ v, J v * nb W.G J v with hE
  have hJ0 : ∀ v, 0 ≤ J v := nbL_nn W y
  have h1 : ∑ v, J v * nb W.G J v ^ 2 ≤ ∑ v, (J v * degL W v) * nb W.G J v := by
    refine Finset.sum_le_sum fun v _ => ?_
    have h2 : nb W.G J v ≤ degL W v := by rw [← lo_nb]; exact nb_mono W.G (nbL_le W y) v
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hJ0 v) (nb_nonneg W.G hJ0 v))
    linarith
  have h2 := pair_comm W.G (fun v => J v * degL W v) J
  have h3 : ∑ v, J v * nb W.G (fun z => J z * degL W z) v ≤
      (∑ v, J v * nb W.G J v ^ 2) + V * degL W y + π * E := by
    rw [← nbL_mass, Finset.mul_sum, hE, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : W.G.Adj y u ∧ W.deg u < 1 / 2
    · have := mul_le_mul_of_nonneg_left (haff u hu.1 hu.2) (hJ0 u)
      linarith
    · have : J u = 0 := by
        change nbL W y u = 0
        unfold nbL lo
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ hu
        · rfl
        · rfl
      rw [show nbL W y u = 0 from this, this]; simp
  have hB0 : 0 ≤ degL W y := by rw [← nbL_mass]; exact Finset.sum_nonneg fun v _ => hJ0 v
  have h4 := mul_le_mul_of_nonneg_right hrV hB0
  have h5 : -π * E ≤ -π * (r * degL W y) := by linarith
  exact le_of_mul_le_mul_left h5 (by linarith)

theorem inner_bound4 {f : ℝ → ℝ} {τ : ℝ} (hτ : TauGe W τ)
    (h : ∀ I : Fin k → ℝ, (∀ v, 0 ≤ I v) → (∀ v, I v ≤ lo W v) → ee W.G I = 0 →
      ∑ v, I v ≤ W.lam - τ → ∑ v, I v * degL W v ≤ f (∑ v, I v))
    (y u : Fin k) (hyu : W.G.Adj y u) :
    nb W.G (fun z => nbL W y z * degL W z) u ≤ f (nb W.G (nbL W y) u) := by
  let I : Fin k → ℝ := fun z => if W.G.Adj u z then nbL W y z else 0
  have hI0 : ∀ v, 0 ≤ I v := fun v => by
    change 0 ≤ if W.G.Adj u v then nbL W y v else 0
    split_ifs
    · exact nbL_nn W y v
    · exact le_rfl
  have hI1 : ∀ v, I v ≤ lo W v := fun v => by
    change (if W.G.Adj u v then nbL W y v else 0) ≤ lo W v
    split_ifs
    · exact nbL_le W y v
    · exact lo_nn W v
  have hsupp : ∀ v, I v ≠ 0 → W.G.Adj u v ∧ W.G.Adj y v := by
    intro v hv
    change (if W.G.Adj u v then nbL W y v else 0) ≠ 0 at hv
    unfold nbL at hv
    split_ifs at hv with h1 h2
    · exact ⟨h1, h2⟩
    · exact absurd rfl hv
    · exact absurd rfl hv
  have hIe : ee W.G I = 0 := by
    unfold ee nb
    rw [Finset.sum_eq_zero fun v _ => ?_, mul_zero]
    by_cases hv : I v = 0
    · rw [hv, zero_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ?_)
    split_ifs with ha
    · by_contra hz
      obtain ⟨a1, a2⟩ := hsupp v hv
      obtain ⟨b1, b2⟩ := hsupp z hz
      exact W.no_k4 hyu a2 b2 a1 b1 ha
    · rfl
  have hm : ∑ v, I v = nb W.G (nbL W y) u := rfl
  have h1 := h I hI0 hI1 hIe (by rw [hm]; exact inner_deg W hτ y u hyu)
  have h2 : ∑ v, I v * degL W v = nb W.G (fun z => nbL W y z * degL W z) u := by
    unfold nb
    refine Finset.sum_congr rfl fun v _ => ?_
    change (if W.G.Adj u v then nbL W y v else 0) * degL W v = _
    split_ifs
    · rfl
    · rw [zero_mul]
  rw [h2, hm] at h1
  exact h1

theorem ind_bound4 (hF : W.FailsStrict (cExt : ℝ)) (he : 0 < eps W) (hl : 1 / 2 < W.lam)
    (hl1 : W.lam < 1)
    (f : ℝ → ℝ) (i1 i2 μ : ℝ) (hhf : ∀ i, 0 ≤ i → i ≤ i1 → i / 2 ≤ f i) (hi1 : 0 ≤ i1)
    (hcov : ∀ i, i1 ≤ i → i ≤ i2 → i ≤ aVal W → W.uMass + 2 * (W.lam - i) * GVal W -
      4 * CVal W * (W.lam - i) ^ 2 ≤ f i)
    (hW : ∀ i, i1 ≤ i → i ≤ i2 → aVal W ≤ i → i * WCoord W ≤ f i)
    (hbal : ∀ i ρ, 0 ≤ i → i2 ≤ i → i ≤ μ → 0 < ρ → ρ ≤ 1 →
      ρ * (1 / 2 + eps W) * i - ρ ^ 2 * (eps W * W.lam + GVal W) + ρ ^ 2 * W.wMass -
          4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 < ρ * f i ∧
      ρ * (1 / 2 + eps W) * i - ρ ^ 2 * (eps W * W.lam + GVal W) + ρ ^ 2 * W.wMass +
          (eps W / 2 - FVal) * (1 - 2 * (i + ρ * tVal W)) -
          4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 < ρ * f i)
    (I : Fin k → ℝ) (hI0 : ∀ v, 0 ≤ I v) (hI1 : ∀ v, I v ≤ lo W v) (hIe : ee W.G I = 0)
    (hm : ∑ v, I v ≤ μ) : ∑ v, I v * degL W v ≤ f (∑ v, I v) := by
  set i := ∑ v, I v with hidef
  have hi0 : 0 ≤ i := Finset.sum_nonneg fun v _ => hI0 v
  have hhalf : ∑ v, I v * degL W v ≤ i / 2 := by
    rw [hidef, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : W.deg v < 1 / 2
    · have : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
      have := mul_le_mul_of_nonneg_left
        (by linarith [degH_add_degL W v] : degL W v ≤ 1 / 2) (hI0 v)
      linarith
    · have h := hI1 v
      unfold lo at h
      rw [ite_eq_right hv] at h
      rw [le_antisymm h (hI0 v)]; simp
  rcases le_or_gt i i1 with h1 | h1
  · exact hhalf.trans (hhf i hi0 h1)
  rcases le_or_gt i i2 with h2 | h2
  · rcases le_or_gt i (aVal W) with ha | ha
    · have := remainder_cost W hF he.le I hI0 hI1 hIe ha
      rw [← hidef] at this
      linarith [hcov i h1.le h2 ha]
    · have h := prof_ratio W hF hl he.le I hI0 hI1 ha.le
      rw [hIe, sub_zero] at h
      exact h.trans (hW i h1.le h2 ha.le)
  · have hil : i ≤ W.lam := by
      rw [hidef, ← lo_sum]; exact Finset.sum_le_sum fun v _ => hI1 v
    obtain ⟨ρ, hρ0, hρ1, h⟩ := ind_balance W hF he hl1 I hI0 hI1 hIe i rfl
      (lt_of_le_of_lt hi1 h1) hil
    obtain ⟨b1, b2⟩ := hbal i ρ hi0 h2.le hm hρ0 hρ1
    have : ρ * ∑ v, I v * degL W v ≤ ρ * f i := by
      rcases h with h | h <;> linarith
    exact le_of_mul_le_mul_left this hρ0

/-- `balCoef` with the extra term `ρ i²`. -/
def bal4 (C : Cell) (V pi i2 e d : ℚ) : Fin 10 → ℚ :=
  let m := 1 / 2 + e - pi
  let t := 1 - C.h1
  ![4 * cQ * i2 ^ 2 - d * (1 - 2 * i2), 8 * cQ * i2 + 2 * d,
    V + i2 ^ 2 - m * i2 + 8 * cQ * i2 * t + 2 * d * t, 4 * cQ, -m + 2 * i2 + 8 * cQ * t,
    e * C.h0 + C.G0 - C.w1 + 4 * cQ * t ^ 2, 0, 1, 0, 0]

theorem evBal4 (C : Cell) (V pi i2 e d : ℚ) (i ρ : ℝ) :
    evQ (bal4 C V pi i2 e d) (i - i2) ρ =
      ρ * (i ^ 2 + V + pi * i) - ρ * (1 / 2 + e) * i + ρ ^ 2 * (e * C.h0 + C.G0 - C.w1) +
        4 * (cExt : ℝ) * (i + ρ * (1 - C.h1)) ^ 2 - d * (1 - 2 * (i + ρ * (1 - C.h1))) := by
  unfold evQ bal4
  simp only [Matrix.cons_val]
  push_cast [cQ_cast]
  ring

/-- `avgOK3` for the bound `i² + V + π i`. -/
def avgOK4 (C : Cell) (s V pi i1 i2 r0 : ℚ) : Bool :=
  let c1 := cQ - C.e1 / 2
  let Wm := 1 / 2 - (cQ - C.w1) / (C.h1 - 1 / 2)
  C.mono && decide (0 < V) && decide (0 ≤ i1) && Cell.quadPos 1 (pi - 1 / 2) V 0 i1 &&
  (decide (i2 ≤ C.h0 - 1 / 2) || (decide (C.w1 ≤ cQ) &&
    Cell.quadPos 1 (pi - Wm) V (C.h0 - 1 / 2) i2)) &&
  decide (pi < 0) && decide (V ≤ -pi * r0) &&
  Cell.quadPos (4 * c1 + 1) (pi + 2 * C.G1 - 8 * c1 * C.h1)
    (V - C.w1 - (C.h1 - 1 / 2) / 2 + C.e1 / 2 + C.G1 - 2 * C.h1 * C.G1 + 4 * c1 * C.h1 ^ 2)
    i1 (min i2 (C.h1 - 1 / 2)) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (bal4 C V pi i2 C.e0 0) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (bal4 C V pi i2 C.e1 0) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (bal4 C V pi i2 C.e0 (C.e0 / 2 - FQ)) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (bal4 C V pi i2 C.e1 (C.e1 / 2 - FQ))

theorem avgOK4_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s V pi i1 i2 r0 : ℚ}
    (g : Good C) (I : InC W C) (hs : TauGe W (aVal W + s)) (hr0 : 0 < r0)
    (h : avgOK4 C s V pi i1 i2 r0 = true) (y : Fin k) :
    ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ (r0 : ℝ) * degL W y := by
  simp only [avgOK4, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hV⟩, hi1⟩, hVi⟩, hW⟩, hpr⟩, hVr⟩, hcov⟩, b1⟩, b2⟩, b3⟩, b4⟩ := h
  have hFp : 0 < FVal := Scaled.F_pos
  have he : 0 < eps W := by linarith [g.e, I.e0]
  have hl1 : W.lam < 1 := lt_of_le_of_lt I.h1 g.h'
  have hi1' : (0 : ℝ) ≤ i1 := by exact_mod_cast hi1
  have hpr' : (pi : ℝ) < 0 := by exact_mod_cast hpr
  have hVr' := (Rat.cast_le (K := ℝ)).mpr hVr
  push_cast at hVr'
  have hr0' : (0 : ℝ) < r0 := by exact_mod_cast hr0
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have ha : 0 < aVal W := by unfold aVal; linarith
  have ha0 : (C.h0 : ℝ) - 1 / 2 ≤ aVal W := by unfold aVal; linarith [I.h0]
  have ha1 : aVal W ≤ (C.h1 : ℝ) - 1 / 2 := by unfold aVal; linarith [I.h1]
  have ht0 : (0 : ℝ) < 1 - C.h1 := by linarith [g.h']
  have htt : (1 : ℝ) - C.h1 ≤ tVal W := by unfold tVal; linarith [I.h1]
  have hc4 : (0 : ℝ) < 4 * (cExt : ℝ) := by norm_num [cExt]
  refine inner_average4 W y V pi r0 hpr' hVr' fun u hyu _ => ?_
  refine inner_bound4 W (f := fun i => i ^ 2 + V + pi * i) hs (fun J hJ0 hJ1 hJe hJm => ?_) y u hyu
  have cov : ∀ i : ℝ, i1 ≤ i → i ≤ i2 → i ≤ aVal W → W.uMass + 2 * (W.lam - i) * GVal W -
      4 * CVal W * (W.lam - i) ^ 2 ≤ i ^ 2 + V + pi * i := by
    intro i a b c
    have h1 := quadPos_sound hcov (z := i) a (by
      rw [Rat.cast_min]; exact le_min b (by push_cast; exact c.trans ha1))
    push_cast [cQ_cast] at h1
    have h2 := mono_bound W g I hm i (hi1'.trans a) c
    linarith
  refine ind_bound4 W hF he hl hl1 (fun i => i ^ 2 + V + pi * i) i1 i2 (W.lam - (aVal W + s))
    (fun i a b => by
      have h1 := quadPos_sound hVi (z := i) (by rw [Rat.cast_zero]; exact a) b
      push_cast at h1
      linarith) hi1' cov ?_ ?_
    J hJ0 hJ1 hJe hJm
  · intro i q a b
    have hi0 : 0 < i := lt_of_lt_of_le ha b
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hW
    rcases hW with hW | ⟨w1, w2⟩
    · have h1 := (Rat.cast_le (K := ℝ)).mpr hW
      push_cast at h1
      have h2 : i = aVal W := le_antisymm (by linarith) b
      have h5 : W.uMass = aVal W * WCoord W + QCoord W := (coord W hl).1
      have h6 : W.lam - i = 1 / 2 := by rw [h2]; unfold aVal; ring
      have h3 := cov i q a h2.le
      rw [h6] at h3
      have h7 : QCoord W = CVal W - GVal W := rfl
      change i * WCoord W ≤ i ^ 2 + V + pi * i
      rw [h2] at h3 ⊢
      linarith
    · have w1' := (Rat.cast_le (K := ℝ)).mpr w1
      have w2' := quadPos_sound w2 (z := i) (by push_cast; exact ha0.trans b) a
      push_cast [cQ_cast] at w1' w2'
      set Wm : ℝ := 1 / 2 - ((cExt : ℝ) - C.w1) / (C.h1 - 1 / 2) with hWm
      have h1 : WCoord W ≤ Wm := by
        unfold WCoord
        have : ((cExt : ℝ) - C.w1) / (C.h1 - 1 / 2) ≤ ((cExt : ℝ) - W.wMass) / aVal W :=
          div_le_div₀ (by linarith [I.w1]) (by linarith [I.w1]) ha ha1
        have e : (W.wMass - (cExt : ℝ)) / aVal W = -(((cExt : ℝ) - W.wMass) / aVal W) := by ring
        rw [hWm]
        linarith
      have h3 := mul_le_mul_of_nonneg_left h1 hi0.le
      change i * WCoord W ≤ i ^ 2 + V + pi * i
      change 0 < 1 * i ^ 2 + (pi - Wm) * i + V at w2'
      linarith
  · intro i ρ hi0 a b hρ hρ1
    have hx0 : 0 ≤ i - i2 := sub_nonneg.mpr a
    have hx1 : i - i2 ≤ ((1 / 2 - s - i2 : ℚ) : ℝ) := by
      push_cast; unfold aVal at b; linarith
    have hy1 : ρ ≤ ((1 : ℚ) : ℝ) := by rw [Rat.cast_one]; exact hρ1
    have hA : ρ ≤ (i - i2) + ((1 : ℚ) : ℝ) := by rw [Rat.cast_one]; linarith
    have p1 := cubOK_sound b1 hx0 hx1 hρ.le hy1 hA
    have p2 := cubOK_sound b2 hx0 hx1 hρ.le hy1 hA
    have p3 := cubOK_sound b3 hx0 hx1 hρ.le hy1 hA
    have p4 := cubOK_sound b4 hx0 hx1 hρ.le hy1 hA
    rw [evBal4] at p1 p2 p3 p4
    push_cast [FQ_cast] at p1 p2 p3 p4
    set κ0 := i + ρ * (1 - (C.h1 : ℝ)) with hκ0
    have q1 := aff_mix (a := ρ * (i ^ 2 + V + pi * i) - ρ * (1 / 2) * i + ρ ^ 2 * (C.G0 - C.w1) +
      4 * (cExt : ℝ) * κ0 ^ 2) (b := ρ ^ 2 * C.h0 - ρ * i) I.e0 I.e1 (by linarith) (by linarith)
    have q2 := aff_mix (a := ρ * (i ^ 2 + V + pi * i) - ρ * (1 / 2) * i + ρ ^ 2 * (C.G0 - C.w1) +
      4 * (cExt : ℝ) * κ0 ^ 2 + FVal * (1 - 2 * κ0))
      (b := ρ ^ 2 * C.h0 - ρ * i - (1 - 2 * κ0) / 2) I.e0 I.e1 (by linarith) (by linarith)
    have hκ00 : 0 ≤ κ0 := add_nonneg hi0 (mul_pos hρ ht0).le
    have hκ : κ0 ≤ i + ρ * tVal W := by
      rw [hκ0]; linarith [mul_le_mul_of_nonneg_left htt hρ.le]
    have hκ2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ00 hκ 2) hc4.le
    have hρ2 : ρ ^ 2 * (eps W * C.h0 + C.G0 - C.w1) ≤
        ρ ^ 2 * (eps W * W.lam + GVal W - W.wMass) :=
      mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_left I.h0 he.le, I.G0, I.w1]) (sq_nonneg ρ)
    have hΔ : 0 ≤ eps W / 2 - FVal := by linarith [g.e, I.e0]
    have hκ3 := mul_le_mul_of_nonneg_left hκ hΔ
    exact ⟨by linarith, by linarith⟩

/-- Floors: modes 0 and 1 as before, mode 2 is `avgOK4`. -/
def floOK4 (C : Cell) (s : ℚ) (f : Flo) : Bool :=
  if f.mode = 2 then
    decide (0 < val f.r0) && decide (val f.r0 < 1) && decide (0 ≤ val f.M0) &&
    decide (val f.M0 * (1 - val f.r0) ≤
      2 * C.w0 + C.h0 * (1 - val f.r0) - 1 / 2 - C.e1 - 2 * C.G1 ∨ val f.M0 = 0) &&
    avgOK4 C s (val f.V) (val f.pi) (val f.i1) (val f.i2) (val f.r0)
  else floOK3 C s f

/-- The exact (affine) missed-mass floor. -/
theorem floor_affine (hl : 1 / 2 < W.lam) (y : Fin k) (r : ℝ)
    (h : ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ r * degL W y) :
    0 ≤ (1 - r) * (degH W y - (W.deg y - 1 / 2)) + r / 2 - 2 * W.wMass + eps W + 2 * GVal W := by
  have h1 := inner_edges W y
  have h2 : degL W y = W.lam - missM W y := by unfold missM; ring
  have h3 := missM_eq W y
  have hu := u_formula W hl
  rw [h2] at h
  have ha : W.lam = aVal W + 1 / 2 := by unfold aVal; ring
  rw [ha, h3] at h
  rw [h3] at h1
  linarith

theorem floOK4_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s : ℚ} {f : Flo}
    (g : Good C) (I : InC W C) (hs : TauGe W (aVal W + s)) (h : floOK4 C s f = true) :
    (0 : ℝ) ≤ (val f.M0 : ℚ) ∧ (0 < val f.r0 ∧ val f.r0 < 1) ∧
    ∀ y : Fin k, ((val f.M0 : ℚ) : ℝ) ≤ missM W y ∧
      ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ ((val f.r0 : ℚ) : ℝ) * degL W y := by
  have e : ∀ y, ∑ v, nbL W y v * nb W.G (nbL W y) v = 2 * ee W.G (nbL W y) := fun y => by
    unfold ee; ring
  unfold floOK4 at h
  split_ifs at h with hm
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h3' : (0 : ℝ) ≤ (val f.M0 : ℚ) := by exact_mod_cast h3
    have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
    have hr1 : ((val f.r0 : ℚ) : ℝ) < 1 := by exact_mod_cast h2
    refine ⟨h3', ⟨h1, h2⟩, fun y => ?_⟩
    have havg := avgOK4_sound W hF g I hs h1 h5 y
    refine ⟨?_, havg⟩
    rcases h4 with h4 | h4
    · refine le_trans ?_ (miss_floor W y _ hr1 havg)
      have h4' := (Rat.cast_le (K := ℝ)).mpr h4
      push_cast at h4'
      rw [le_div_iff₀ (by linarith), u_formula W hl]
      have := mul_le_mul_of_nonneg_right I.h0 (by linarith : 0 ≤ 1 - ((val f.r0 : ℚ) : ℝ))
      unfold aVal
      linarith [I.w0, I.e1, I.G1]
    · rw [h4, Rat.cast_zero]
      unfold missM
      linarith [degL_le_lam W y]
  · obtain ⟨h1, h2⟩ := floOK3_sound W hF g I hs h
    simp only [floOK3, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h1, ⟨h.1.1.1.1, h.1.1.1.2⟩, fun y => ⟨(h2 y).1, ?_⟩⟩
    rw [e]
    linarith [(h2 y).2]

end DHK4.Shoulder
