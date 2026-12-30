module

public import DHK4.Profile.PhiNonpos

/-! # The PROFILE cell theorem: scalar conditions and `Φ > 0` on a cell refute every graph in it -/

@[expose] public section

namespace DHK4.Profile
open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts DHK4.Shoulder
open scoped BigOperators

/-! ## The cap for high degrees past `r` -/

noncomputable def xcap (l e g : ℝ) : ℝ :=
  if 1 - l - 2 * (e + g - KK e (1 / 2)) ≤ 1 / 2 then 1 - l - 2 * (e + g - KK e (1 / 2))
  else (1 - l - 2 * (e + g)) / (1 - 4 * KK e (1 / 2))

variable {k : ℕ} (W : WeightedK4Free k)

theorem x_cap (hF : W.FailsStrict (cExt : ℝ)) {l e g r : ℝ} (hlh : l ≤ W.lam) (hl : 0 < l)
    (he : e ≤ eps W) (he2 : e < 2 * (cExt : ℝ)) (hg : g ≤ GVal W) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hgap : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2) {v : Fin k} (hv : ¬ W.deg v < 1 / 2)
    (hx : r ≤ degH W v) : degH W v ≤ xcap l e g := by
  have hF0 := F_pos
  have hmiss := Z_sub_highT_le W v (1 / 2) fun u => by linarith [W.deg_le_one u]
  rw [← eps_add_G_eq_Z] at hmiss
  have ht : tVal W = 1 - W.lam := rfl
  rw [ht] at hmiss
  have hc : (cExt : ℝ) = 425 / 6498 := by norm_num [cExt]
  have hden : 0 < 1 - 4 * KK e (1 / 2) := by
    rw [hc] at he2; unfold KK; linarith
  have hx1 : degH W v ≤ 1 := by
    have := degH_le_t W v; rw [ht] at this; linarith
  set x := degH W v
  -- the two bounds
  have b1 : x ≤ 1 / 2 → x ≤ 1 - l - 2 * (e + g - KK e (1 / 2)) := fun h => by
    have h1 := T_mid hF hv hr hr2 hgap hx h
    have h2 := KK_mono (e := eps W) h (by norm_num)
    have h3 : KK (eps W) (1 / 2) - KK e (1 / 2) = (eps W - e) / 2 := by unfold KK; ring
    linarith
  have b2 : 1 / 2 ≤ x → x * (1 - 4 * KK e (1 / 2)) ≤ 1 - l - 2 * (e + g) := fun h => by
    have h1 := T_right hF hv hr hr2 hgap h
    have h3 : KK (eps W) (1 / 2) = KK e (1 / 2) + (eps W - e) / 2 := by unfold KK; ring
    rw [h3] at h1
    have h4 := mul_le_mul_of_nonneg_right hx1 (sub_nonneg.mpr he)
    linarith
  unfold xcap
  split_ifs with h
  · rcases le_total x (1 / 2) with h1 | h1
    · exact b1 h1
    · have h2 := b2 h1
      have h3 : (x - 1 / 2) * (1 - 4 * KK e (1 / 2)) ≤ 0 := by linarith
      exact b1 (by linarith [nonpos_of_mul_nonpos_left h3 hden])
  · push Not at h
    rw [le_div_iff₀ hden]
    rcases le_total x (1 / 2) with h1 | h1
    · have := mul_le_mul_of_nonneg_right h1 hden.le
      linarith
    · exact b2 h1

/-! ## The chosen lower bound for the high cost -/

noncomputable def wv (kind : ℕ) (h e G : ℝ) : ℝ :=
  if kind = 0 then 4 * (cExt : ℝ) * (1 - h) ^ 2
  else if kind = 1 then (cExt : ℝ) + (h - 1 / 2) *
    (4 * h * ((cExt : ℝ) - e / 2) + 2 * ((cExt : ℝ) - e / 2 - G) - 1 / 2)
  else if kind = 2 then G + (e - (h - 1 / 2)) / 2
  else (G + 1 / 2 + e - h * (3 / 2 - h)) / 2

theorem wv_le (hF : W.FailsStrict (cExt : ℝ)) (h0 : 0 < W.lam) (h1 : W.lam < 1) {kind : ℕ}
    (hk0 : kind = 0 → W.lam ≤ 1 / 2) (hk1 : kind = 1 → 1 / 2 ≤ W.lam) :
    wv kind W.lam (eps W) (GVal W) ≤ W.wMass := by
  obtain ⟨a, b, c, d⟩ := high_cost_lower W _ _ _ hF rfl rfl rfl h0 h1
  unfold wv
  split_ifs with g0 g1 g2
  exacts [c (hk0 g0), d (hk1 g1), a, b]

/-! ## Quadratic checks at a clipped stationary point -/

noncomputable def clip (lo hi x : ℝ) : ℝ := min hi (max lo x)

theorem quad_clip {α β γ lo hi x : ℝ} (hα : 0 < α) (h1 : lo ≤ x) (h2 : x ≤ hi)
    (h : 0 ≤ α * clip lo hi (-β / (2 * α)) ^ 2 + β * clip lo hi (-β / (2 * α)) + γ) :
    0 ≤ α * x ^ 2 + β * x + γ := by
  obtain ⟨m, hm⟩ : ∃ m, m = -β / (2 * α) := ⟨_, rfl⟩
  have hβ : β = -2 * α * m := by rw [hm]; field_simp
  rw [← hm] at h
  have key : 0 ≤ (x - clip lo hi m) * (x + clip lo hi m - 2 * m) := by
    unfold clip
    rcases le_total m lo with g | g
    · rw [max_eq_left g, min_eq_right (h1.trans h2)]
      exact mul_nonneg (by linarith) (by linarith)
    · rw [max_eq_right g]
      rcases le_total hi m with g2 | g2
      · rw [min_eq_left g2]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · rw [min_eq_right g2]
        have := sq_nonneg (x - m)
        linarith
  have := mul_nonneg hα.le key
  rw [hβ] at h ⊢
  linarith

/-! ## Cells -/

/-- `W` lies in the cell; the last coordinate is the mass of the weighted profile `P = θ w`. -/
structure InCell (l h1 e E g G1 p0 p1 : ℝ) : Prop where
  h_lo : l ≤ W.lam
  h_hi : W.lam ≤ h1
  e_lo : e ≤ eps W
  e_hi : eps W ≤ E
  G_lo : g ≤ GVal W
  G_hi : GVal W ≤ G1
  p_lo : p0 ≤ ∑ v, Pf W v
  p_hi : ∑ v, Pf W v ≤ p1

/-- No strictly failing graph lies in the cell. -/
def CellRefutes (l h1 e E g G1 p0 p1 : ℝ) : Prop :=
  ∀ (k : ℕ) (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) → InCell W l h1 e E g G1 p0 p1 → False

/-- The scalar conditions of PROFILE sections 1 to 4 at a sign leaf. All are closed inequalities
between rational expressions of the cell ends and the witnesses `r,b,s,z,A,B,V,kind`. -/
structure Leaf (l h1 e E g G1 r b s z A B V : ℝ) (kind : ℕ) : Prop where
  l_pos : 0 < l
  h1_lt : h1 < 1
  e_big : 2 * FVal < e
  e_small : e < 2 * (cExt : ℝ)
  g_nn : 0 ≤ g
  r_pos : 0 < r
  r_half : r < 1 / 2
  gap : (E / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2
  b0 : 0 ≤ b
  b1 : b ≤ 1
  B0 : 0 ≤ B
  V0 : 0 ≤ V
  s_big : 1 / 2 ≤ s + l
  z_ok : z = 0 ∨ 1 ≤ z
  k0 : kind = 0 → h1 ≤ 1 / 2
  k1 : kind = 1 → 1 / 2 ≤ l
  left0 : r ≤ A / 2
  leftr : 0 ≤ A - B * r
  leftm : B = 0 ∨ 0 ≤ B * clip 0 r (-(1 - A - B / 2) / (2 * B)) ^ 2
    + (1 - A - B / 2) * clip 0 r (-(1 - A - B / 2) / (2 * B)) + (A / 2 - r)
  right : r < xcap l e g →
    Tp E (xcap l e g) - KK E r ≤
      V + min (g * (A - B * xcap l e g)) (G1 * (A - B * xcap l e g)) ∧
    (b = 1 ∨ (s ≤ (1 - b / 2) * r ∧
      0 ≤ (1 - b / 2) ^ 2 * clip r (xcap l e g)
            (-(-(2 * (1 - b / 2) * s) - (1 - b) * (Sl E (xcap l e g) r + G1 / l)) / (2 * (1 - b / 2) ^ 2)) ^ 2
          + (-(2 * (1 - b / 2) * s) - (1 - b) * (Sl E (xcap l e g) r + G1 / l)) * clip r (xcap l e g)
            (-(-(2 * (1 - b / 2) * s) - (1 - b) * (Sl E (xcap l e g) r + G1 / l)) / (2 * (1 - b / 2) ^ 2))
          + (s ^ 2 + (1 - b) * (Sl E (xcap l e g) r + G1 / l) * r)))

/-- **The PROFILE cell theorem.** -/
theorem leaf_refutes {l h1 e E g G1 p0 p1 r b s z A B V : ℝ} {kind : ℕ}
    (L : Leaf l h1 e E g G1 r b s z A B V kind)
    (hΦ : ∀ h ε G p, l ≤ h → h ≤ h1 → e ≤ ε → ε ≤ E → g ≤ G → G ≤ G1 → p0 ≤ p → p ≤ p1 →
      0 < Phi r b s z A B V (wv kind h ε G) h ε G p) : CellRefutes l h1 e E g G1 p0 p1 := by
  intro k W hF C
  have hlp := L.l_pos; have hr := L.r_pos; have hr2 := L.r_half
  have hb0 := L.b0; have hb1 := L.b1
  have hgap' : (eps W / 2 - FVal) * (1 - 2 * r) < FVal * r ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith [C.e_hi] : eps W / 2 - FVal ≤ E / 2 - FVal)
      (by linarith : 0 ≤ 1 - 2 * r)
    linarith [L.gap]
  have hw := wv_le W hF (kind := kind) (by linarith [C.h_lo]) (by linarith [C.h_hi, L.h1_lt])
    (fun h => C.h_hi.trans (L.k0 h)) (fun h => (L.k1 h).trans C.h_lo)
  have hleft : ∀ x, 0 ≤ x → x ≤ r → r - x ≤ (A - B * x) * (1 / 2 - x) := by
    intro x h0 h1
    rcases L.leftm with h | h
    · have a1 := L.left0; have a2 := L.leftr
      rw [h, zero_mul, sub_zero] at a2
      rw [h, zero_mul, sub_zero]
      -- linear in `x`
      have a3 := mul_nonneg a2 (by linarith : 0 ≤ 1 / 2 - r)
      have a4 := mul_nonneg h0 a3
      have a5 := mul_nonneg (by linarith : 0 ≤ r - x) (by linarith : 0 ≤ A / 2 - r)
      refine sub_nonneg.mp (nonneg_of_mul_nonneg_right (a := r) ?_ hr)
      linarith
    · rcases L.B0.eq_or_lt with hB | hB
      · rw [← hB] at h ⊢
        have a1 := L.left0; have a2 := L.leftr
        rw [← hB, zero_mul, sub_zero] at a2
        rw [zero_mul, sub_zero]
        have a3 := mul_nonneg a2 (by linarith : 0 ≤ 1 / 2 - r)
        have a4 := mul_nonneg h0 a3
        have a5 := mul_nonneg (by linarith : 0 ≤ r - x) (by linarith : 0 ≤ A / 2 - r)
        refine sub_nonneg.mp (nonneg_of_mul_nonneg_right (a := r) ?_ hr)
        linarith
      · linarith [quad_clip hB h0 h1 h]
  have hcon := phi_nonpos W hF (z := z) hlp C.h_lo (by linarith [C.e_lo, L.e_big]) C.e_hi L.g_nn C.G_lo C.G_hi hr hr2 L.gap
    hb0 hb1 L.B0 L.V0 L.s_big L.z_ok hw hleft
    (fun v hv hx => x_cap W hF C.h_lo hlp C.e_lo L.e_small C.G_lo hr hr2 hgap' hv hx)
    (fun hX => by
      obtain ⟨g1, g2⟩ := L.right hX
      refine ⟨g1, g2.imp id fun ⟨g3, g4⟩ => ⟨g3, fun y hy hy2 => ?_⟩⟩
      have hlm : 0 < (1 - b / 2) ^ 2 := pow_pos (by linarith) 2
      linarith [quad_clip hlm hy hy2 g4])
  exact absurd (hΦ _ _ _ _ C.h_lo C.h_hi C.e_lo C.e_hi C.G_lo C.G_hi C.p_lo C.p_hi) (not_lt.mpr hcon)

/-! ## Empty cells, splits and the root -/

/-- Convexity of the upper bound for `G` in `h`. -/
theorem G_top_convex {l h h1 e U : ℝ} (h1' : l ≤ h) (h2 : h ≤ h1)
    (a : (1 - l) ^ 2 / 3 + (l - 1 / 2 - e) / 2 ≤ U) (b : (1 - h1) ^ 2 / 3 + (h1 - 1 / 2 - e) / 2 ≤ U) :
    (1 - h) ^ 2 / 3 + (h - 1 / 2 - e) / 2 ≤ U := by
  rcases h1'.eq_or_lt with h3 | h3
  · rw [← h3]; exact a
  have h4 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr a)
  have h5 := mul_nonneg (sub_nonneg.mpr h1') (sub_nonneg.mpr b)
  have h6 := mul_nonneg (mul_nonneg (sub_nonneg.mpr h1') (sub_nonneg.mpr h2)) (by linarith : 0 ≤ h1 - l)
  refine sub_nonneg.mp (nonneg_of_mul_nonneg_right (a := h1 - l) ?_ (by linarith))
  linarith

theorem G_top (hh : InCell W l h1 e E g G1 p0 p1) :
    GVal W ≤ (1 - W.lam) ^ 2 / 3 + (W.lam - 1 / 2 - e) / 2 := by
  have h := GVal_upper W
  have := hh.e_lo
  unfold tVal aVal at h
  linarith

theorem void_refutes {l h1 e E g G1 p0 p1 : ℝ}
    (h : 1 < l + p0 ∨ p1 / 2 < e + g ∨
      ((1 - l) ^ 2 / 3 + (l - 1 / 2 - e) / 2 < g ∧ (1 - h1) ^ 2 / 3 + (h1 - 1 / 2 - e) / 2 < g)) :
    CellRefutes l h1 e E g G1 p0 p1 := by
  intro k W _ C
  rcases h with h | h | ⟨h2, h3⟩
  · linarith [p_le_t W, C.p_lo, C.h_lo]
  · linarith [Z_le_half_p W, C.p_hi, C.e_lo, C.G_lo]
  · have h4 := (G_top W C).trans
      (G_top_convex C.h_lo C.h_hi (le_max_left _ _) (le_max_right _ _))
    linarith [C.G_lo, max_lt h2 h3]

theorem split_h {l h1 e E g G1 p0 p1 : ℝ} (m : ℝ) (a : CellRefutes l m e E g G1 p0 p1)
    (b : CellRefutes m h1 e E g G1 p0 p1) : CellRefutes l h1 e E g G1 p0 p1 := fun k W hF C =>
  (le_total W.lam m).elim (fun h => a k W hF { C with h_hi := h }) fun h => b k W hF { C with h_lo := h }
theorem split_e {l h1 e E g G1 p0 p1 : ℝ} (m : ℝ) (a : CellRefutes l h1 e m g G1 p0 p1)
    (b : CellRefutes l h1 m E g G1 p0 p1) : CellRefutes l h1 e E g G1 p0 p1 := fun k W hF C =>
  (le_total (eps W) m).elim (fun h => a k W hF { C with e_hi := h }) fun h => b k W hF { C with e_lo := h }
theorem split_G {l h1 e E g G1 p0 p1 : ℝ} (m : ℝ) (a : CellRefutes l h1 e E g m p0 p1)
    (b : CellRefutes l h1 e E m G1 p0 p1) : CellRefutes l h1 e E g G1 p0 p1 := fun k W hF C =>
  (le_total (GVal W) m).elim (fun h => a k W hF { C with G_hi := h }) fun h => b k W hF { C with G_lo := h }
theorem split_p {l h1 e E g G1 p0 p1 : ℝ} (m : ℝ) (a : CellRefutes l h1 e E g G1 p0 m)
    (b : CellRefutes l h1 e E g G1 m p1) : CellRefutes l h1 e E g G1 p0 p1 := fun k W hF C =>
  (le_total (∑ v, Pf W v) m).elim (fun h => a k W hF { C with p_hi := h }) fun h => b k W hF { C with p_lo := h }

/-- The root cell covers the whole `(h, ε)` rectangle. `g = 0` needs nothing; a positive `g` is
supplied by the small deficit test, whose theorem is the argument `hSD`. -/
theorem root_refutes {l h1 e E g G1 : ℝ} (hR : CellRefutes l h1 e E g G1 0 (1 - l))
    (hG1 : (1 - l) ^ 2 / 3 + (l - 1 / 2 - e) / 2 ≤ G1) (hG2 : (1 - h1) ^ 2 / 3 + (h1 - 1 / 2 - e) / 2 ≤ G1)
    (hl : 0 < l) (h11 : h1 < 1) (he : 2 * FVal < e) (hg0 : 0 ≤ g)
    (hg : g = 0 ∨ (SmallDeficitSpec ∧ ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧ p < 1 - l ∧
      (1 / 2 - p) ^ 2 / 4 + 2 * p * ((1 / 2 - p) / 2 + E + g) + 2 * p ^ 2 * (1 / 2 + E) <
        4 * (cExt : ℝ) * (1 / 2 + p) ^ 2 ∧
      (∀ G ε : ℝ, (G = 0 ∨ G = g) → e ≤ ε → ε ≤ E →
        0 < FVal / 4 + (ε + G) ^ 2 / (1 - l) -
          (if l < 1 / 2 then 2 * (ε / 2 - FVal / 4) * (ε + G) else 0) -
          (ε / 2 + G + FVal / 4) * G / p)))
    (k : ℕ) (W : WeightedK4Free k) (hF : W.FailsStrict (cExt : ℝ)) (h_lo : l ≤ W.lam) (h_hi : W.lam ≤ h1)
    (e_lo : e ≤ eps W) (e_hi : eps W ≤ E) : False := by
  have hG : g ≤ GVal W := by
    rcases hg with h | ⟨hSD, p, p0, p1, p2, q1, q2⟩
    · rw [h]; exact GVal_nonneg W
    · exact (hSD W l e E g p hF hl h_lo (by linarith) he e_lo e_hi hg0 p0 p1 p2 q1 q2).le
  have htop := GVal_upper W
  unfold tVal aVal at htop
  exact hR k W hF
    { h_lo := h_lo, h_hi := h_hi, e_lo := e_lo, e_hi := e_hi, G_lo := hG
      G_hi := by linarith [G_top_convex h_lo h_hi hG1 hG2]
      p_lo := p_nonneg W
      p_hi := by linarith [p_le_t W] }

end DHK4.Profile
