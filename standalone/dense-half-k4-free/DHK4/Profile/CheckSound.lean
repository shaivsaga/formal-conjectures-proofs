module

public import DHK4.Profile.CtlSound
public import DHK4.GlobalBlueprint

/-! # Soundness of the integer PROFILE checker -/

@[expose] public section

namespace DHK4.Profile
open DenseHalfK4Free DHK4.Cover DHK4.Shoulder
open scoped BigOperators
namespace Ck

theorem quad_spec {α β γ u v : ℤ} (H : quad α β γ u v = true) {y : ℝ} (h1 : (u : ℝ) ≤ y) (h2 : y ≤ v) :
    0 ≤ (α : ℝ) * y ^ 2 + β * y + γ := by
  simp only [quad, Bool.and_eq_true, Bool.or_eq_true, nn_iff, ps_iff] at H
  obtain ⟨h0, (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩⟩ := H
  · have h0 : (0 : ℝ) ≤ α := by exact_mod_cast h0
    have a : (0 : ℝ) ≤ α * u * u + β * u + γ := by exact_mod_cast a
    have b : (0 : ℝ) ≤ 2 * α * u + β := by exact_mod_cast b
    linarith [mul_nonneg h0 (sq_nonneg (y - u)), mul_nonneg b (sub_nonneg.mpr h1)]
  · have h0 : (0 : ℝ) ≤ α := by exact_mod_cast h0
    have a : (0 : ℝ) ≤ α * v * v + β * v + γ := by exact_mod_cast a
    have b : (0 : ℝ) ≤ -(2 * α * v + β) := by exact_mod_cast b
    linarith [mul_nonneg h0 (sq_nonneg (v - y)), mul_nonneg b (sub_nonneg.mpr h2)]
  · have a : (0 : ℝ) < α := by exact_mod_cast a
    have b : (0 : ℝ) ≤ 4 * α * γ - β * β := by exact_mod_cast b
    refine nonneg_of_mul_nonneg_right (a := (α : ℝ)) ?_ a
    linarith [sq_nonneg (2 * α * y + β)]

theorem quadPos_spec {α β γ u v : ℤ} (H : quadPos α β γ u v = true) {y : ℝ} (h1 : (u : ℝ) ≤ y)
    (h2 : y ≤ v) : 0 < (α : ℝ) * y ^ 2 + β * y + γ := by
  simp only [quadPos, Bool.and_eq_true, Bool.or_eq_true, nn_iff, ps_iff] at H
  obtain ⟨h0, (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩⟩ := H
  · have h0 : (0 : ℝ) ≤ α := by exact_mod_cast h0
    have a : (0 : ℝ) < α * u * u + β * u + γ := by exact_mod_cast a
    have b : (0 : ℝ) ≤ 2 * α * u + β := by exact_mod_cast b
    linarith [mul_nonneg h0 (sq_nonneg (y - u)), mul_nonneg b (sub_nonneg.mpr h1)]
  · have h0 : (0 : ℝ) ≤ α := by exact_mod_cast h0
    have a : (0 : ℝ) < α * v * v + β * v + γ := by exact_mod_cast a
    have b : (0 : ℝ) ≤ -(2 * α * v + β) := by exact_mod_cast b
    linarith [mul_nonneg h0 (sq_nonneg (v - y)), mul_nonneg b (sub_nonneg.mpr h2)]
  · have a : (0 : ℝ) < α := by exact_mod_cast a
    have b : (0 : ℝ) < 4 * α * γ - β * β := by exact_mod_cast b
    refine pos_of_mul_pos_right (a := (α : ℝ)) ?_ a.le
    linarith [sq_nonneg (2 * α * y + β)]

variable {l h1 e E g G p0 p1 r b s z A B V X : ℤ} {kind : ℕ}
  {l' h1' e' E' g' G' p0' p1' r' b' s' z' A' B' V' X' : ℝ}

/-- The tested number is an upper bound for `xcap`. -/
theorem cap_spec (hl : (l : ℝ) = 1000000 * l') (he : (e : ℝ) = 1000000 * e') (hg : (g : ℝ) = 1000000 * g')
    (hX : (X : ℝ) = 1000000000000 * X') (he2 : e' < 2 * (cExt : ℝ)) (H : capOK l e g X = true) :
    xcap l' e' g' ≤ X' := by
  rw [c_eq] at he2
  have hb : ((25992 * 1000000 - 2 * ((1000000 - l - e - 2 * g) * 25992 - 151 * 1000000) : ℤ) : ℝ)
      = 2 * (25992 * 1000000) * (1 / 2 - (1 - l' - 2 * (e' + g' - KK e' (1 / 2)))) := by
    unfold KK; rw [F_eq]; push_cast; rw [hl, he, hg]; ring
  unfold xcap
  dsimp only [capOK] at H
  split_ifs at H ⊢ with c1 c2 c2
  · rw [nn_iff] at H
    have H : (0 : ℝ) ≤ X * (25992 * 1000000) - ((1000000 - l - e - 2 * g) * 25992 - 151 * 1000000) * 1000000000000 := by exact_mod_cast H
    rw [hX, hl, he, hg] at H
    unfold KK; rw [F_eq]; linarith
  · exfalso; apply c2
    rw [nn_iff]
    have : (0 : ℝ) ≤ ((25992 * 1000000 - 2 * ((1000000 - l - e - 2 * g) * 25992 - 151 * 1000000) : ℤ) : ℝ) := by
      rw [hb]; linarith
    exact_mod_cast this
  · exfalso; apply c1
    rw [nn_iff] at c2
    have c2 : (0 : ℝ) ≤ ((25992 * 1000000 - 2 * ((1000000 - l - e - 2 * g) * 25992 - 151 * 1000000) : ℤ) : ℝ) := by
      exact_mod_cast c2
    rw [hb] at c2; linarith
  · rw [nn_iff] at H
    have H : (0 : ℝ) ≤ X * (12996 * 1000000 - 25992 * e + 151 * 1000000) - (1000000 - l - 2 * e - 2 * g) * 12996 * 1000000000000 := by
      exact_mod_cast H
    rw [hX, hl, he, hg] at H
    unfold KK; rw [F_eq, div_le_iff₀ (by linarith)]; linarith

theorem right_spec (hl : (l : ℝ) = 1000000 * l') (hE : (E : ℝ) = 1000000 * E') (hg : (g : ℝ) = 1000000 * g')
    (hG : (G : ℝ) = 1000000 * G') (hr : (r : ℝ) = 1000000 * r') (hb : (b : ℝ) = 1000000 * b') (hs : (s : ℝ) = 1000000 * s')
    (hA : (A : ℝ) = 1000000 * A') (hB : (B : ℝ) = 1000000 * B') (hV : (V : ℝ) = 1000000 * V') (hX : (X : ℝ) = 1000000000000 * X')
    (hlp : 0 < l') (hb1 : b' ≤ 1) (H : right l E g G r b s A B V X = true) :
    Tp E' X' - KK E' r' ≤ V' + min (g' * (A' - B' * X')) (G' * (A' - B' * X')) ∧
      (b' = 1 ∨ (s' ≤ (1 - b' / 2) * r' ∧ ∀ y, r' ≤ y → y ≤ X' →
        (1 - b') * (Sl E' X' r' + G' / l') * (y - r') ≤ ((1 - b' / 2) * y - s') ^ 2)) := by
  simp only [right, Bool.and_eq_true, Bool.or_eq_true] at H
  obtain ⟨⟨H1, H2⟩, H3⟩ := H
  have hsm : nn (1000000000000 - 2 * X) = true ↔ X' ≤ 1 / 2 := by
    rw [nn_iff]
    have : (0 : ℤ) ≤ 1000000000000 - 2 * X ↔ (0 : ℝ) ≤ 1000000000000 - 2 * X := by exact_mod_cast Iff.rfl
    rw [this, hX]
    constructor <;> intro h <;> linarith
  constructor
  · rw [← sub_le_iff_le_add', le_min_iff]
    rw [nn_iff] at H1 H2
    by_cases hc : nn (1000000000000 - 2 * X) = true
    · have hc' := hsm.mp hc
      simp only [hc, ite_true] at H1 H2
      have H1 : (0 : ℝ) ≤ 25992 * (V * 1000000 * 1000000000000 + g * (A * 1000000000000 - B * X)) - 302 * ((1000000000000 - r * 1000000) * (1000000000000 - r * 1000000)
        - (1000000000000 - X) * (1000000000000 - X)) := by exact_mod_cast H1
      have H2 : (0 : ℝ) ≤ 25992 * (V * 1000000 * 1000000000000 + G * (A * 1000000000000 - B * X)) - 302 * ((1000000000000 - r * 1000000) * (1000000000000 - r * 1000000)
        - (1000000000000 - X) * (1000000000000 - X)) := by exact_mod_cast H2
      rw [hV, hg, hA, hB, hX, hr] at H1
      rw [hV, hG, hA, hB, hX, hr] at H2
      unfold Tp; rw [ite_eq_left hc']; unfold KK; rw [F_eq]
      constructor <;> linarith
    · have hc' : ¬ X' ≤ 1 / 2 := fun h => hc (hsm.mpr h)
      simp only [hc, Bool.false_eq_true, ite_false] at H1 H2
      have H1 : (0 : ℝ) ≤ 25992 * (V * 1000000 * 1000000000000 + g * (A * 1000000000000 - B * X)) - (X * (25992 * E * 1000000 - 151 * 1000000000000)
        - 12996 * E * 1000000 * 1000000000000 + 302 * ((1000000000000 - r * 1000000) * (1000000000000 - r * 1000000))) := by exact_mod_cast H1
      have H2 : (0 : ℝ) ≤ 25992 * (V * 1000000 * 1000000000000 + G * (A * 1000000000000 - B * X)) - (X * (25992 * E * 1000000 - 151 * 1000000000000)
        - 12996 * E * 1000000 * 1000000000000 + 302 * ((1000000000000 - r * 1000000) * (1000000000000 - r * 1000000))) := by exact_mod_cast H2
      rw [hV, hg, hA, hB, hX, hr, hE] at H1
      rw [hV, hG, hA, hB, hX, hr, hE] at H2
      unfold Tp; rw [ite_eq_right hc']; unfold KK; rw [F_eq]
      constructor <;> linarith
  · rcases H3 with H3 | ⟨H3, H4⟩
    · left
      rw [nn_iff] at H3
      have H3 : (0 : ℝ) ≤ b - 1000000 := by exact_mod_cast H3
      rw [hb] at H3; linarith
    · right
      rw [nn_iff] at H3
      have H3 : (0 : ℝ) ≤ (2 * 1000000 - b) * r - 2 * 1000000 * s := by exact_mod_cast H3
      rw [hb, hr, hs] at H3
      refine ⟨by linarith, fun y hy1 hy2 => ?_⟩
      -- the integer slope bounds `Sl`
      obtain ⟨S, hS, hSl⟩ : ∃ S : ℤ, S = (if nn (1000000000000 - 2 * X) = true then 604 * (1000000 - r) else
          if nn (25992 * E - 151 * 1000000 - 604 * (1000000 - r)) = true then 25992 * E - 151 * 1000000 else 604 * (1000000 - r))
          ∧ Sl E' X' r' ≤ (S : ℝ) / (25992 * 1000000) := by
        refine ⟨_, rfl, ?_⟩
        have e1 : ((604 * (1000000 - r) : ℤ) : ℝ) / (25992 * 1000000) = 2 * FVal * (1 - r') := by
          rw [F_eq]; push_cast; rw [hr]; ring
        have e2 : ((25992 * E - 151 * 1000000 : ℤ) : ℝ) / (25992 * 1000000) = 2 * KK E' (1 / 2) := by
          unfold KK; rw [F_eq]; push_cast; rw [hE]; ring
        unfold Sl
        by_cases hc : nn (1000000000000 - 2 * X) = true
        · rw [ite_eq_left hc, ite_eq_left (hsm.mp hc), e1]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hsm.mpr h))]
          by_cases hd : nn (25992 * E - 151 * 1000000 - 604 * (1000000 - r)) = true
          · rw [ite_eq_left hd, e2]
            refine max_le ?_ le_rfl
            rw [← e1, ← e2]
            rw [nn_iff] at hd
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact_mod_cast (by linarith : 604 * (1000000 - r) ≤ 25992 * E - 151 * 1000000)
          · rw [ite_eq_right hd, e1]
            refine max_le le_rfl ?_
            rw [← e1, ← e2]
            rw [nn_iff] at hd
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact_mod_cast (by linarith : 25992 * E - 151 * 1000000 ≤ 604 * (1000000 - r))
      rw [← hS] at H4
      have hq := quad_spec H4 (y := 1000000000000 * y) (by push_cast; rw [hr]; linarith) (by rw [hX]; linarith)
      push_cast at hq
      obtain ⟨S', hS'⟩ : ∃ S' : ℝ, (S : ℝ) = 25992 * 1000000 * S' := ⟨(S : ℝ) / (25992 * 1000000), by ring⟩
      have hSl' : Sl E' X' r' ≤ S' := by
        refine hSl.trans (le_of_eq ?_); rw [hS']; ring
      rw [hS', hl, hb, hs, hG, hr] at hq
      have key : 0 ≤ l' * ((1 - b' / 2) * y - s') ^ 2 - (1 - b') * (S' * l' + G') * (y - r') := by
        linarith
      have h3 : (1 - b') * (S' + G' / l') * (y - r') ≤ ((1 - b' / 2) * y - s') ^ 2 := by
        refine le_of_mul_le_mul_left ?_ hlp
        have : l' * ((1 - b') * (S' + G' / l') * (y - r')) = (1 - b') * (S' * l' + G') * (y - r') := by
          field_simp
        rw [this]; linarith
      refine le_trans ?_ h3
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)

theorem leaf_sound (hl : (l : ℝ) = 1000000 * l') (hh1 : (h1 : ℝ) = 1000000 * h1') (he : (e : ℝ) = 1000000 * e')
    (hE : (E : ℝ) = 1000000 * E') (hg : (g : ℝ) = 1000000 * g') (hG : (G : ℝ) = 1000000 * G')
    (hp0 : (p0 : ℝ) = 1000000 * p0') (hp1 : (p1 : ℝ) = 1000000 * p1')
    (hr : (r : ℝ) = 1000000 * r') (hb : (b : ℝ) = 1000000 * b') (hs : (s : ℝ) = 1000000 * s') (hz : (z : ℝ) = 1000000 * z')
    (hA : (A : ℝ) = 1000000 * A') (hB : (B : ℝ) = 1000000 * B') (hV : (V : ℝ) = 1000000 * V')
    (H : leaf l h1 e E g G p0 p1 r b s z A B V kind = true) :
    CellRefutes l' h1' e' E' g' G' p0' p1' := by
  simp only [leaf, side, Bool.and_eq_true, nn_iff, ps_iff] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩, c13⟩, c14⟩, c15⟩, c16⟩, c17⟩,
    c18⟩ := H
  have c1 : (0 : ℝ) < l := by exact_mod_cast c1
  have c2 : (0 : ℝ) < 1000000 - h1 := by exact_mod_cast c2
  have c3 : (0 : ℝ) < 12996 * e - 302 * 1000000 := by exact_mod_cast c3
  have c4 : (0 : ℝ) < 1700 * 1000000 - 12996 * e := by exact_mod_cast c4
  have c5 : (0 : ℝ) ≤ g := by exact_mod_cast c5
  have c6 : (0 : ℝ) < r := by exact_mod_cast c6
  have c7 : (0 : ℝ) < 1000000 - 2 * r := by exact_mod_cast c7
  have c8 : (0 : ℝ) < 302 * (r * r) - (12996 * E - 302 * 1000000) * (1000000 - 2 * r) := by exact_mod_cast c8
  have c9 : (0 : ℝ) ≤ b := by exact_mod_cast c9
  have c10 : (0 : ℝ) ≤ 1000000 - b := by exact_mod_cast c10
  have c11 : (0 : ℝ) ≤ B := by exact_mod_cast c11
  have c12 : (0 : ℝ) ≤ V := by exact_mod_cast c12
  have c13 : (0 : ℝ) ≤ 2 * (s + l) - 1000000 := by exact_mod_cast c13
  rw [hl] at c1; rw [hh1] at c2; rw [he] at c3 c4; rw [hg] at c5; rw [hr] at c6 c7; rw [hr, hE] at c8
  rw [hb] at c9 c10; rw [hB] at c11; rw [hV] at c12; rw [hs, hl] at c13
  have hzz : z' = 0 ∨ 1 ≤ z' := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, nn_iff] at c14
    rcases c14 with h | ⟨h, h'⟩
    · right
      have h : (0 : ℝ) ≤ z - 1000000 := by exact_mod_cast h
      rw [hz] at h; linarith
    · left
      have h : (0 : ℝ) ≤ -z := by exact_mod_cast h
      have h' : (0 : ℝ) ≤ z := by exact_mod_cast h'
      rw [hz] at h h'; linarith
  have k0 : kind = 0 → h1' ≤ 1 / 2 := by
    rintro rfl
    simp only [nn_iff] at c15
    have h : (0 : ℝ) ≤ 1000000 - 2 * h1 := by exact_mod_cast c15
    rw [hh1] at h; linarith
  have k1 : kind = 1 → 1 / 2 ≤ l' := by
    rintro rfl
    simp only [nn_iff] at c15
    have h : (0 : ℝ) ≤ 2 * l - 1000000 := by exact_mod_cast c15
    rw [hl] at h; linarith
  obtain ⟨X', hX⟩ : ∃ X' : ℝ, ((capX l e g : ℤ) : ℝ) = 1000000000000 * X' := ⟨(capX l e g : ℝ) / 1000000000000, by ring⟩
  have hcap := cap_spec hl he hg hX (by rw [c_eq]; linarith) c17.1
  have hr1 : r' < 1 / 2 := by linarith
  have hgap : (E' / 2 - FVal) * (1 - 2 * r') < FVal * r' ^ 2 := by rw [F_eq]; linarith
  intro k W hF C
  have hgap' : (eps W / 2 - FVal) * (1 - 2 * r') < FVal * r' ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith [C.e_hi] : eps W / 2 - FVal ≤ E' / 2 - FVal)
      (by linarith : 0 ≤ 1 - 2 * r')
    linarith
  have hw := wv_le W hF (kind := kind) (by linarith [C.h_lo]) (by linarith [C.h_hi])
    (fun h => C.h_hi.trans (k0 h)) (fun h => (k1 h).trans C.h_lo)
  have hcon := phi_nonpos W hF (r := r') (b := b') (s := s') (z := z') (A := A') (B := B') (V := V') (X := X')
    (l := l') (by linarith) C.h_lo (by rw [F_eq]; linarith [C.e_lo]) C.e_hi (by linarith) C.G_lo C.G_hi
    (by linarith) hr1 hgap (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hzz hw
    (fun x h0 h2 => by
      have h := quad_spec c16 (y := 1000000 * x) (by push_cast; linarith) (by rw [hr]; linarith)
      push_cast at h
      rw [hA, hB, hr] at h
      linarith)
    (fun v hv hx => (x_cap W hF C.h_lo (by linarith) C.e_lo (by rw [c_eq]; linarith) C.G_lo (by linarith) hr1
      hgap' hv hx).trans hcap)
    (fun hrX => by
      have h := c17.2
      simp only [Bool.or_eq_true, nn_iff] at h
      rcases h with h | h
      · exfalso
        have h : (0 : ℝ) ≤ r * 1000000 - (capX l e g : ℤ) := by exact_mod_cast h
        rw [hr, hX] at h; linarith
      · exact right_spec hl hE hg hG hr hb hs hA hB hV hX (by linarith) (by linarith) h)
  have hpos := phi_pos_of_ctl (by linarith : 0 < l')
    (signs_spec hr hb hs hz hA hB hV hl hh1 he hE hg hG hp0 hp1 c18)
    _ _ _ _ C.h_lo C.h_hi C.e_lo C.e_hi C.G_lo C.G_hi C.p_lo C.p_hi
  exact absurd hpos (not_lt.mpr hcon)

theorem void_sound (hl : (l : ℝ) = 1000000 * l') (hh1 : (h1 : ℝ) = 1000000 * h1') (he : (e : ℝ) = 1000000 * e')
    (hg : (g : ℝ) = 1000000 * g') (hp0 : (p0 : ℝ) = 1000000 * p0') (hp1 : (p1 : ℝ) = 1000000 * p1')
    (H : void l h1 e g p0 p1 = true) : CellRefutes l' h1' e' E' g' G' p0' p1' := by
  apply void_refutes
  simp only [void, Bool.or_eq_true, Bool.and_eq_true, ps_iff] at H
  rcases H with (h | h) | ⟨h, h'⟩
  · left
    have h : (0 : ℝ) < l + p0 - 1000000 := by exact_mod_cast h
    rw [hl, hp0] at h; linarith
  · right; left
    have h : (0 : ℝ) < 2 * (e + g) - p1 := by exact_mod_cast h
    rw [he, hg, hp1] at h; linarith
  · right; right
    have h : (0 : ℝ) < 6 * 1000000 * g - 2 * ((1000000 - l) * (1000000 - l)) - 3 * 1000000 * (l - 500000 - e) := by exact_mod_cast h
    have h' : (0 : ℝ) < 6 * 1000000 * g - 2 * ((1000000 - h1) * (1000000 - h1)) - 3 * 1000000 * (h1 - 500000 - e) := by
      exact_mod_cast h'
    rw [hl, he, hg] at h
    rw [hh1, he, hg] at h'
    constructor <;> linarith

theorem nat_rel (m : ℕ) : ((Int.ofNat m : ℤ) : ℝ) = 1000000 * ((m : ℝ) / 1000000) := by
  rw [Int.ofNat_eq_natCast, Int.cast_natCast]; ring

theorem run_sound (t : Tree) : ∀ {l h1 e E g G p0 p1 : ℤ} {l' h1' e' E' g' G' p0' p1' : ℝ},
    (l : ℝ) = 1000000 * l' → (h1 : ℝ) = 1000000 * h1' → (e : ℝ) = 1000000 * e' → (E : ℝ) = 1000000 * E' →
    (g : ℝ) = 1000000 * g' → (G : ℝ) = 1000000 * G' → (p0 : ℝ) = 1000000 * p0' → (p1 : ℝ) = 1000000 * p1' →
    run t l h1 e E g G p0 p1 = true → CellRefutes l' h1' e' E' g' G' p0' p1' := by
  induction t with
  | H m a b iha ihb =>
    intro l h1 e E g G p0 p1 l' h1' e' E' g' G' p0' p1' c1 c2 c3 c4 c5 c6 c7 c8 H
    simp only [run, Bool.and_eq_true] at H
    exact split_h _ (iha c1 (nat_rel m) c3 c4 c5 c6 c7 c8 H.1) (ihb (nat_rel m) c2 c3 c4 c5 c6 c7 c8 H.2)
  | E m a b iha ihb =>
    intro l h1 e E g G p0 p1 l' h1' e' E' g' G' p0' p1' c1 c2 c3 c4 c5 c6 c7 c8 H
    simp only [run, Bool.and_eq_true] at H
    exact split_e _ (iha c1 c2 c3 (nat_rel m) c5 c6 c7 c8 H.1) (ihb c1 c2 (nat_rel m) c4 c5 c6 c7 c8 H.2)
  | G m a b iha ihb =>
    intro l h1 e E g G p0 p1 l' h1' e' E' g' G' p0' p1' c1 c2 c3 c4 c5 c6 c7 c8 H
    simp only [run, Bool.and_eq_true] at H
    exact split_G _ (iha c1 c2 c3 c4 c5 (nat_rel m) c7 c8 H.1) (ihb c1 c2 c3 c4 (nat_rel m) c6 c7 c8 H.2)
  | P m a b iha ihb =>
    intro l h1 e E g G p0 p1 l' h1' e' E' g' G' p0' p1' c1 c2 c3 c4 c5 c6 c7 c8 H
    simp only [run, Bool.and_eq_true] at H
    exact split_p _ (iha c1 c2 c3 c4 c5 c6 c7 (nat_rel m) H.1) (ihb c1 c2 c3 c4 c5 c6 (nat_rel m) c8 H.2)
  | V =>
    intro l h1 e E g G p0 p1 l' h1' e' E' g' G' p0' p1' c1 c2 c3 c4 c5 c6 c7 c8 H
    exact void_sound c1 c2 c3 c5 c7 c8 H
  | T r b s z A B V k =>
    intro l h1 e E g G p0 p1 l' h1' e' E' g' G' p0' p1' c1 c2 c3 c4 c5 c6 c7 c8 H
    exact leaf_sound c1 c2 c3 c4 c5 c6 c7 c8 (nat_rel r) (nat_rel b) (nat_rel s) (nat_rel z) (nat_rel A)
      (nat_rel B) (nat_rel V) H

/-! ## The root -/

theorem smallQ_spec {p γ : ℤ} {p' γ' : ℝ} (hl : (l : ℝ) = 1000000 * l') (he : (e : ℝ) = 1000000 * e')
    (hE : (E : ℝ) = 1000000 * E') (hp : (p : ℝ) = 1000000 * p') (hγ : (γ : ℝ) = 1000000 * γ') (h0 : 0 < p') (h1 : l' < 1)
    (H : smallQ l e E p γ = true) {ε : ℝ} (a : e' ≤ ε) (b : ε ≤ E') :
    0 < FVal / 4 + (ε + γ') ^ 2 / (1 - l') -
      (if l' < 1 / 2 then 2 * (ε / 2 - FVal / 4) * (ε + γ') else 0) - (ε / 2 + γ' + FVal / 4) * γ' / p' := by
  have ht : 0 < 1 - l' := by linarith
  have hc : nn (2 * l - 1000000) = true ↔ ¬ l' < 1 / 2 := by
    rw [nn_iff]
    have : (0 : ℤ) ≤ 2 * l - 1000000 ↔ (0 : ℝ) ≤ 2 * l - 1000000 := by exact_mod_cast Iff.rfl
    rw [this, hl, not_lt]
    constructor <;> intro h <;> linarith
  refine pos_of_mul_pos_right (a := (1 - l') * p') ?_ (mul_pos ht h0).le
  have hq := quadPos_spec H (y := 1000000 * ε) (by rw [he]; linarith) (by rw [hE]; linarith)
  by_cases h : l' < 1 / 2
  · have h' : ¬ nn (2 * l - 1000000) = true := fun q => (hc.mp q) h
    simp only [h', Bool.false_eq_true, ite_false] at hq
    push_cast at hq
    rw [hl, hp, hγ] at hq
    rw [ite_eq_left h, F_eq]
    have e1 : (1 - l') * p' * (151 / 12996 / 4 + (ε + γ') ^ 2 / (1 - l') - 2 * (ε / 2 - 151 / 12996 / 4) * (ε + γ')
        - (ε / 2 + γ' + 151 / 12996 / 4) * γ' / p')
        = (1 - l') * p' * (151 / 12996 / 4) + p' * (ε + γ') ^ 2
          - (1 - l') * p' * (2 * (ε / 2 - 151 / 12996 / 4) * (ε + γ'))
          - (1 - l') * ((ε / 2 + γ' + 151 / 12996 / 4) * γ') := by field_simp
    rw [e1]; linarith
  · have h' : nn (2 * l - 1000000) = true := hc.mpr h
    simp only [h', ite_true] at hq
    push_cast at hq
    rw [hl, hp, hγ] at hq
    rw [ite_eq_right h, F_eq]
    have e1 : (1 - l') * p' * (151 / 12996 / 4 + (ε + γ') ^ 2 / (1 - l') - 0
        - (ε / 2 + γ' + 151 / 12996 / 4) * γ' / p')
        = (1 - l') * p' * (151 / 12996 / 4) + p' * (ε + γ') ^ 2
          - (1 - l') * ((ε / 2 + γ' + 151 / 12996 / 4) * γ') := by field_simp; ring
    rw [e1]; linarith

end Ck

open Ck

/-- The density and `λ` window of a certificate. -/
def Cert.m0 (c : Cert) : ℚ := 1 / 2 + c.e / 1000000
def Cert.m1 (c : Cert) : ℚ := 1 / 2 + c.E / 1000000
def Cert.h0 (c : Cert) : ℚ := c.l / 1000000
def Cert.h1 (c : Cert) : ℚ := c.u / 1000000

theorem check_sound_core (c : Cert) (hSD : c.g = 0 ∨ SmallDeficitSpec) (H : check c = true) :
    DHK4.Rect c.m0 c.m1 c.h0 c.h1 := by
  simp only [check, rootOK, top, Bool.and_eq_true, nn_iff, ps_iff] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, hrun⟩ := H
  have rl := nat_rel c.l; have rh := nat_rel c.u; have re := nat_rel c.e; have rE := nat_rel c.E
  have rg := nat_rel c.g; have rG := nat_rel c.G; have rp := nat_rel c.p
  have hroot := run_sound c.tree rl rh re rE rg rG (p0' := 0) (p1' := 1 - (c.l : ℝ) / 1000000)
    (by push_cast; ring) (by rw [Int.cast_sub, nat_rel]; push_cast; ring) hrun
  have c1 : (0 : ℝ) < (Int.ofNat c.l : ℤ) := by exact_mod_cast c1
  have c2 : (0 : ℝ) < 1000000 - (Int.ofNat c.u : ℤ) := by exact_mod_cast c2
  have c3 : (0 : ℝ) < 12996 * (Int.ofNat c.e : ℤ) - 302 * 1000000 := by exact_mod_cast c3
  have c5 : (0 : ℝ) ≤ 6 * 1000000 * (Int.ofNat c.G : ℤ) - 2 * ((1000000 - (Int.ofNat c.l : ℤ)) * (1000000 - (Int.ofNat c.l : ℤ)))
    - 3 * 1000000 * ((Int.ofNat c.l : ℤ) - 500000 - (Int.ofNat c.e : ℤ)) := by exact_mod_cast c5
  have c6 : (0 : ℝ) ≤ 6 * 1000000 * (Int.ofNat c.G : ℤ) - 2 * ((1000000 - (Int.ofNat c.u : ℤ)) * (1000000 - (Int.ofNat c.u : ℤ)))
    - 3 * 1000000 * ((Int.ofNat c.u : ℤ) - 500000 - (Int.ofNat c.e : ℤ)) := by exact_mod_cast c6
  rw [rl] at c1; rw [rh] at c2; rw [re] at c3; rw [rl, re, rG] at c5; rw [rh, re, rG] at c6
  intro k W hF m0 m1 q0 q1
  have d0 : (c.e : ℝ) / 1000000 ≤ eps W := by
    unfold Cert.m0 at m0; push_cast at m0; unfold eps; linarith
  have d1 : eps W ≤ (c.E : ℝ) / 1000000 := by
    unfold Cert.m1 at m1; push_cast at m1; unfold eps; linarith
  have d2 : (c.l : ℝ) / 1000000 ≤ W.lam := by unfold Cert.h0 at q0; push_cast at q0; exact q0
  have d3 : W.lam ≤ (c.u : ℝ) / 1000000 := by unfold Cert.h1 at q1; push_cast at q1; exact q1
  refine root_refutes hroot (by linarith) (by linarith) (by linarith) (by linarith) (by rw [F_eq]; linarith)
    (by positivity) ?_ k W hF d2 d3 d0 d1
  rcases hSD with h | hSD
  · left; rw [h]; norm_num
  simp only [Bool.or_eq_true, nn_iff] at c7
  rcases c7 with c7 | c7
  · left
    have h : (0 : ℝ) ≤ -(Int.ofNat c.g : ℤ) := by exact_mod_cast c7
    rw [rg] at h
    have : (0 : ℝ) ≤ (c.g : ℝ) / 1000000 := by positivity
    linarith
  · right
    simp only [small, Bool.and_eq_true, ps_iff] at c7
    obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := c7
    have a1 : (0 : ℝ) < (Int.ofNat c.p : ℤ) := by exact_mod_cast a1
    have a2 : (0 : ℝ) < 1000000 - 2 * (Int.ofNat c.p : ℤ) := by exact_mod_cast a2
    have a3 : (0 : ℝ) < 1000000 - (Int.ofNat c.l : ℤ) - (Int.ofNat c.p : ℤ) := by exact_mod_cast a3
    have a4 : (0 : ℝ) < 13600 * 1000000 * ((1000000 + 2 * (Int.ofNat c.p : ℤ)) * (1000000 + 2 * (Int.ofNat c.p : ℤ)))
      - 12996 * (1000000 * ((1000000 - 2 * (Int.ofNat c.p : ℤ)) * (1000000 - 2 * (Int.ofNat c.p : ℤ)))
        + 8 * 1000000 * (Int.ofNat c.p : ℤ) * (1000000 - 2 * (Int.ofNat c.p : ℤ) + 4 * (Int.ofNat c.E : ℤ)
          + 4 * (Int.ofNat c.g : ℤ))
        + 16 * ((Int.ofNat c.p : ℤ) * (Int.ofNat c.p : ℤ)) * (1000000 + 2 * (Int.ofNat c.E : ℤ))) := by
      exact_mod_cast a4
    rw [rp] at a1 a2; rw [rl, rp] at a3; rw [rp, rE, rg] at a4
    refine ⟨hSD, (c.p : ℝ) / 1000000, by linarith, by linarith, by linarith, by rw [c_eq]; linarith, ?_⟩
    rintro G ε (rfl | rfl) b1 b2
    · exact smallQ_spec rl re rE rp (by push_cast; ring) (by linarith) (by linarith) a5 b1 b2
    · exact smallQ_spec rl re rE rp rg (by linarith) (by linarith) a6 b1 b2

/-- **Soundness of the PROFILE checker.** The small deficit theorem is needed only for `g₀ > 0`. -/
theorem profile_check_sound (hSD : SmallDeficitSpec) (c : Cert) (h : check c = true) :
    DHK4.Rect c.m0 c.m1 c.h0 c.h1 := check_sound_core c (Or.inr hSD) h

theorem profile_check_sound_zero (c : Cert) (hg : c.g = 0) (h : check c = true) :
    DHK4.Rect c.m0 c.m1 c.h0 c.h1 := check_sound_core c (Or.inl hg) h

end DHK4.Profile
