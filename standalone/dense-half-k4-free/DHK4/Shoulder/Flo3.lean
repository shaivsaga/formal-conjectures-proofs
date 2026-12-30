module

public import DHK4.Shoulder.Cover3
public import DHK4.Shoulder.Sound2B

/-! The affine bound for the degree integral with the cover regime extended past mass `a`. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} (W : WeightedK4Free k)

theorem ind_affine3 (hF : W.FailsStrict (cExt : ℝ)) (he : 0 < eps W) (hl : 1 / 2 < W.lam)
    (hl1 : W.lam < 1)
    (V π i1 i2 μ : ℝ) (hV : 0 ≤ V) (hV1 : i1 / 2 ≤ V + π * i1) (hi1 : 0 ≤ i1)
    (hcov : ∀ i, i1 ≤ i → i ≤ i2 → i ≤ aVal W → W.uMass + 2 * (W.lam - i) * GVal W -
      4 * CVal W * (W.lam - i) ^ 2 ≤ V + π * i)
    (hW : ∀ i, i1 ≤ i → i ≤ i2 → aVal W ≤ i → i * WCoord W ≤ V + π * i)
    (hbal : ∀ i ρ, 0 ≤ i → i2 ≤ i → i ≤ μ → 0 < ρ → ρ ≤ 1 →
      ρ * (1 / 2 + eps W) * i - ρ ^ 2 * (eps W * W.lam + GVal W) + ρ ^ 2 * W.wMass -
          4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 < ρ * (V + π * i) ∧
      ρ * (1 / 2 + eps W) * i - ρ ^ 2 * (eps W * W.lam + GVal W) + ρ ^ 2 * W.wMass +
          (eps W / 2 - FVal) * (1 - 2 * (i + ρ * tVal W)) -
          4 * (cExt : ℝ) * (i + ρ * tVal W) ^ 2 < ρ * (V + π * i))
    (I : Fin k → ℝ) (hI0 : ∀ v, 0 ≤ I v) (hI1 : ∀ v, I v ≤ lo W v) (hIe : ee W.G I = 0)
    (hm : ∑ v, I v ≤ μ) : ∑ v, I v * degL W v ≤ V + π * ∑ v, I v := by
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
  · rcases hi1.eq_or_lt with q | q
    · have : i = 0 := le_antisymm (by rw [q]; exact h1) hi0
      rw [this] at hhalf ⊢
      linarith
    · have e : i1 * (V + π * i - i / 2) = (i1 - i) * V + i * (V + π * i1 - i1 / 2) := by ring
      have h2 : 0 ≤ i1 * (V + π * i - i / 2) := by
        rw [e]
        exact add_nonneg (mul_nonneg (by linarith) hV) (mul_nonneg hi0 (by linarith))
      have := nonneg_of_mul_nonneg_right h2 q
      linarith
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
    have : ρ * ∑ v, I v * degL W v ≤ ρ * (V + π * i) := by
      rcases h with h | h <;> linarith
    exact le_of_mul_le_mul_left this hρ0

/-- `avgOK` with the regime `a ≤ i ≤ i2`, where `d(I) ≤ i W`. -/
def avgOK3 (C : Cell) (s V pi i1 i2 r0 : ℚ) : Bool :=
  let c1 := cQ - C.e1 / 2
  let Wm := 1 / 2 - (cQ - C.w1) / (C.h1 - 1 / 2)
  C.mono && decide (0 ≤ V) && decide (0 ≤ i1) && decide (i1 / 2 ≤ V + pi * i1) &&
  (decide (i2 ≤ C.h0 - 1 / 2) || (decide (C.w1 ≤ cQ) &&
    decide (Wm * (C.h0 - 1 / 2) ≤ V + pi * (C.h0 - 1 / 2)) && decide (Wm * i2 ≤ V + pi * i2))) &&
  decide (pi ≤ r0) && decide (V + pi * r0 ≤ r0 ^ 2) &&
  Cell.quadPos (4 * c1) (pi + 2 * C.G1 - 8 * c1 * C.h1)
    (V - C.w1 - (C.h1 - 1 / 2) / 2 + C.e1 / 2 + C.G1 - 2 * C.h1 * C.G1 + 4 * c1 * C.h1 ^ 2)
    i1 (min i2 (C.h1 - 1 / 2)) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (C.balCoef V pi i2 C.e0 0) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (C.balCoef V pi i2 C.e1 0) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (C.balCoef V pi i2 C.e0 (C.e0 / 2 - FQ)) &&
  cubOK 16 10000000000 (1 / 2 - s - i2) 1 1 (C.balCoef V pi i2 C.e1 (C.e1 / 2 - FQ))

def floOK3 (C : Cell) (s : ℚ) (f : Flo) : Bool :=
  let r0 := val f.r0
  let M0 := val f.M0
  decide (0 < r0) && decide (r0 < 1) && decide (0 ≤ M0) &&
  decide (M0 * (1 - r0) ≤ 2 * C.w0 + C.h0 * (1 - r0) - 1 / 2 - C.e1 - 2 * C.G1 ∨ M0 = 0) &&
  (if f.mode = 0 then decide (1 / 2 - s ≤ r0)
   else avgOK3 C s (val f.V) (val f.pi) (val f.i1) (val f.i2) r0)

theorem avgOK3_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s V pi i1 i2 r0 : ℚ}
    (g : Good C) (I : InC W C) (hs : TauGe W (aVal W + s)) (hr0 : 0 < r0)
    (h : avgOK3 C s V pi i1 i2 r0 = true) (y : Fin k) :
    ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ (r0 : ℝ) * degL W y := by
  simp only [avgOK3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hV⟩, hi1⟩, hVi⟩, hW⟩, hpr⟩, hVr⟩, hcov⟩, b1⟩, b2⟩, b3⟩, b4⟩ := h
  have hFp : 0 < FVal := Scaled.F_pos
  have he : 0 < eps W := by linarith [g.e, I.e0]
  have hl1 : W.lam < 1 := lt_of_le_of_lt I.h1 g.h'
  have hV' : (0 : ℝ) ≤ V := by exact_mod_cast hV
  have hi1' : (0 : ℝ) ≤ i1 := by exact_mod_cast hi1
  have hVi' := (Rat.cast_le (K := ℝ)).mpr hVi
  have hpr' : (pi : ℝ) ≤ r0 := by exact_mod_cast hpr
  have hVr' := (Rat.cast_le (K := ℝ)).mpr hVr
  push_cast at hVi' hVr'
  have hr0' : (0 : ℝ) < r0 := by exact_mod_cast hr0
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have ha : 0 < aVal W := by unfold aVal; linarith
  have ha0 : (C.h0 : ℝ) - 1 / 2 ≤ aVal W := by unfold aVal; linarith [I.h0]
  have ha1 : aVal W ≤ (C.h1 : ℝ) - 1 / 2 := by unfold aVal; linarith [I.h1]
  have ht0 : (0 : ℝ) < 1 - C.h1 := by linarith [g.h']
  have htt : (1 : ℝ) - C.h1 ≤ tVal W := by unfold tVal; linarith [I.h1]
  have hc4 : (0 : ℝ) < 4 * (cExt : ℝ) := by norm_num [cExt]
  refine inner_average W y V pi r0 hpr' hr0' hVr' fun u hyu _ => ?_
  refine inner_affine W hs (fun J hJ0 hJ1 hJe hJm => ?_) y u hyu
  have cov : ∀ i : ℝ, i1 ≤ i → i ≤ i2 → i ≤ aVal W → W.uMass + 2 * (W.lam - i) * GVal W -
      4 * CVal W * (W.lam - i) ^ 2 ≤ V + pi * i := by
    intro i a b c
    have h1 := quadPos_sound hcov (z := i) a (by
      rw [Rat.cast_min]; exact le_min b (by push_cast; exact c.trans ha1))
    push_cast [cQ_cast] at h1
    have h2 := mono_bound W g I hm i (hi1'.trans a) c
    linarith
  refine ind_affine3 W hF he hl hl1 V pi i1 i2 (W.lam - (aVal W + s)) hV' hVi' hi1' cov ?_ ?_
    J hJ0 hJ1 hJe hJm
  · intro i q a b
    have hi0 : 0 < i := lt_of_lt_of_le ha b
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hW
    rcases hW with hW | ⟨⟨w1, w2⟩, w3⟩
    · have h1 := (Rat.cast_le (K := ℝ)).mpr hW
      push_cast at h1
      have h2 : i = aVal W := le_antisymm (by linarith) b
      have h5 : W.uMass = aVal W * WCoord W + QCoord W := (coord W hl).1
      have h6 : W.lam - i = 1 / 2 := by rw [h2]; unfold aVal; ring
      have h3 := cov i q a h2.le
      rw [h6] at h3
      have h7 : QCoord W = CVal W - GVal W := rfl
      rw [h2] at h3 ⊢
      linarith
    · have w1' := (Rat.cast_le (K := ℝ)).mpr w1
      have w2' := (Rat.cast_le (K := ℝ)).mpr w2
      have w3' := (Rat.cast_le (K := ℝ)).mpr w3
      push_cast [cQ_cast] at w1' w2' w3'
      set Wm : ℝ := 1 / 2 - ((cExt : ℝ) - C.w1) / (C.h1 - 1 / 2) with hWm
      have h1 : WCoord W ≤ Wm := by
        unfold WCoord
        have : ((cExt : ℝ) - C.w1) / (C.h1 - 1 / 2) ≤ ((cExt : ℝ) - W.wMass) / aVal W :=
          div_le_div₀ (by linarith [I.w1]) (by linarith [I.w1]) ha ha1
        have e : (W.wMass - (cExt : ℝ)) / aVal W = -(((cExt : ℝ) - W.wMass) / aVal W) := by ring
        rw [hWm]
        linarith
      refine (mul_le_mul_of_nonneg_left h1 hi0.le).trans ?_
      rcases le_total 0 (Wm - pi) with q | q
      · linarith [mul_le_mul_of_nonneg_left a q]
      · linarith [mul_le_mul_of_nonneg_left (ha0.trans b) (neg_nonneg.mpr q)]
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
    rw [evBal] at p1 p2 p3 p4
    push_cast [FQ_cast] at p1 p2 p3 p4
    set κ0 := i + ρ * (1 - (C.h1 : ℝ)) with hκ0
    have q1 := aff_mix (a := ρ * (V + pi * i) - ρ * (1 / 2) * i + ρ ^ 2 * (C.G0 - C.w1) +
      4 * (cExt : ℝ) * κ0 ^ 2) (b := ρ ^ 2 * C.h0 - ρ * i) I.e0 I.e1 (by linarith) (by linarith)
    have q2 := aff_mix (a := ρ * (V + pi * i) - ρ * (1 / 2) * i + ρ ^ 2 * (C.G0 - C.w1) +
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

theorem floOK3_sound (hF : W.FailsStrict (cExt : ℝ)) {C : Cell} {s : ℚ} {f : Flo}
    (g : Good C) (I : InC W C) (hs : TauGe W (aVal W + s)) (h : floOK3 C s f = true) :
    (0 : ℝ) ≤ (val f.M0 : ℚ) ∧ ∀ y : Fin k, ((val f.M0 : ℚ) : ℝ) ≤ missM W y ∧
      ee W.G (nbL W y) ≤ ((val f.r0 : ℚ) : ℝ) * degL W y / 2 := by
  simp only [floOK3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h3' : (0 : ℝ) ≤ (val f.M0 : ℚ) := by exact_mod_cast h3
  refine ⟨h3', fun y => ?_⟩
  rw [← and_comm]
  have hl : 1 / 2 < W.lam := lt_of_lt_of_le g.h I.h0
  have hr0 : (0 : ℝ) < (val f.r0 : ℚ) := by exact_mod_cast h1
  have hr1 : ((val f.r0 : ℚ) : ℝ) < 1 := by exact_mod_cast h2
  have hB0 : 0 ≤ degL W y := by rw [← lo_nb]; exact nb_nonneg W.G (lo_nn W) y
  have havg : ∑ v, nbL W y v * nb W.G (nbL W y) v ≤ ((val f.r0 : ℚ) : ℝ) * degL W y := by
    split_ifs at h5 with hm
    · have h5' := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h5)
      push_cast at h5'
      refine (inner_max W hs y).trans (mul_le_mul_of_nonneg_right ?_ hB0)
      unfold aVal; linarith
    · exact avgOK3_sound W hF g I hs h1 h5 y
  refine ⟨by
    have e : ∑ v, nbL W y v * nb W.G (nbL W y) v = 2 * ee W.G (nbL W y) := by unfold ee; ring
    rw [e] at havg
    linarith, ?_⟩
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

end DHK4.Shoulder
