module

public import DHK4.Shoulder.Checker4

/-! Soundness of the version-4 sign leaf (multiplier terms, sixteen corners). -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} {W : WeightedK4Free k}

/-- The first form in real terms, `w` free. -/
noncomputable def rB (I : IC) (S : SP) (x Y e t G ω : ℝ) : ℝ :=
  fA ((S.aU : ℝ) / 1000000000000) ((S.pl : ℝ) / 1000000) ((S.q : ℝ) / 1000000)
    ((S.z : ℝ) / 1000000) ((S.al : ℝ) / 1000000) ((S.be : ℝ) / 1000000) ((S.mu : ℝ) / 1000000)
    ((S.th : ℝ) / 1000000)
    ((2 * ((S.al : ℝ) / 1000000) + (S.mu : ℝ) / 1000000 * ((I.h0 : ℝ) / 1000000 - 1 / 2 +
        (S.s : ℝ) / 1000000) - 2 * ((S.th : ℝ) / 1000000) * ((S.pl : ℝ) / 1000000)) * ω) x Y e t G

/-- The exact floor and the exact budget. -/
noncomputable def rN (r x Y e G ω : ℝ) : ℝ := (1 - r) * (x - Y) + r / 2 - 2 * ω + e + 2 * G
noncomputable def rD (r s x Y e t G ω : ℝ) : ℝ :=
  (1 - r) * (t / 2 + 2 * ω - e - G + x * (x - Y - t - s)) + (x - t) * (2 * ω - e - 2 * G + 1 / 2 - r)

theorem aZw_le (I : IC) (S : SP) (e t G ω : ℤ) (ht : t ≤ 1000000) (hth : 0 ≤ S.th) {u w x Y : ℝ}
    (hx : (S.X : ℝ) * u = 1000000 * x) (hY : (S.Yb : ℝ) * w = 1000000 * Y) :
    (S.aZw I e t G ω).ev u w ≤ 1000000000000000000000000 *
      rB I S x Y ((e : ℝ) / 1000000) ((t : ℝ) / 1000000) ((G : ℝ) / 1000000)
        ((ω : ℝ) / 1000000) := by
  have hth' : (0 : ℝ) ≤ S.th := by exact_mod_cast hth
  have ht' : (t : ℝ) ≤ 1000000 := by exact_mod_cast ht
  have hr : 0 ≤ (S.th : ℝ) * ((1000000 - (t : ℝ)) * (1000000000000 * FVal / 4 - 2904739919)) :=
    mul_nonneg hth' (mul_nonneg (by linarith) (by rw [F_eq]; norm_num))
  have e1 : 1000000000000000000000000 *
      rB I S x Y ((e : ℝ) / 1000000) ((t : ℝ) / 1000000) ((G : ℝ) / 1000000) ((ω : ℝ) / 1000000) -
      (S.aZw I e t G ω).ev u w =
      (S.th : ℝ) * ((1000000 - (t : ℝ)) * (1000000000000 * FVal / 4 - 2904739919)) := by
    unfold rB fA SP.aZw Z2.ev
    push_cast
    have hxx : (S.X : ℝ) ^ 2 * u ^ 2 = 1000000000000 * x ^ 2 := by
      rw [← mul_pow, hx]; ring
    have hYY : (S.Yb : ℝ) ^ 2 * w ^ 2 = 1000000000000 * Y ^ 2 := by
      rw [← mul_pow, hY]; ring
    have hxY : (S.X : ℝ) * S.Yb * (u * w) = 1000000000000 * (x * Y) := by
      have : (S.X : ℝ) * S.Yb * (u * w) = (S.X * u) * (S.Yb * w) := by ring
      rw [this, hx, hY]; ring
    linear_combination ((S.al : ℝ) * t * 1000000 + S.mu * S.aU) * hx +
      ((S.be : ℝ) * t * 1000000) * hY + ((S.mu : ℝ) * t) * hxx -
      ((1000000 + S.mu - S.th : ℝ) * t) * hxY - ((S.th : ℝ) * t) * hYY
  linarith

theorem nZ_ev (S : SP) (e G ω : ℤ) {u w x Y : ℝ} (hx : (S.X : ℝ) * u = 1000000 * x)
    (hY : (S.Yb : ℝ) * w = 1000000 * Y) : (S.nZ e G ω).ev u w = 1000000000000 *
      rN ((S.r0 : ℝ) / 1000000) x Y ((e : ℝ) / 1000000) ((G : ℝ) / 1000000)
        ((ω : ℝ) / 1000000) := by
  unfold SP.nZ Z1.ev rN
  push_cast
  linear_combination (1000000 - (S.r0 : ℝ)) * hx - (1000000 - (S.r0 : ℝ)) * hY

theorem dZ_ev (S : SP) (e t G ω : ℤ) {u w x Y : ℝ} (hx : (S.X : ℝ) * u = 1000000 * x)
    (hY : (S.Yb : ℝ) * w = 1000000 * Y) : (S.dZ e t G ω).ev u w = 1000000000000000000 *
      rD ((S.r0 : ℝ) / 1000000) ((S.s : ℝ) / 1000000) x Y ((e : ℝ) / 1000000)
        ((t : ℝ) / 1000000) ((G : ℝ) / 1000000) ((ω : ℝ) / 1000000) := by
  have hxx : (S.X : ℝ) ^ 2 * u ^ 2 = 1000000000000 * x ^ 2 := by
    rw [← mul_pow, hx]; ring
  have hxY : (S.X : ℝ) * S.Yb * (u * w) = 1000000000000 * (x * Y) := by
    have : (S.X : ℝ) * S.Yb * (u * w) = (S.X * u) * (S.Yb * w) := by ring
    rw [this, hx, hY]; ring
  unfold SP.dZ Z2.ev rD
  push_cast
  linear_combination ((2 * (ω : ℝ) - e - 2 * G + 500000 - S.r0) * 1000000 -
    (1000000 - (S.r0 : ℝ)) * (t + S.s)) * hx + (1000000 - (S.r0 : ℝ)) * hxx -
    (1000000 - (S.r0 : ℝ)) * hxY

theorem corn4_eq (I : IC) : SP.corn4 I =
    ((SP.corn I).map fun c => (c.1, c.2.1, c.2.2, I.w0)) ++
      ((SP.corn I).map fun c => (c.1, c.2.1, c.2.2, I.w1)) := rfl

/-- Sixteen corners settle a form that is affine in each of `e, t, G, w`. -/
theorem corn4_pos {I : IC} {S : SP} {f : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h1 : ∀ x y l b c d, f (x + l * (y - x)) b c d = f x b c d + l * (f y b c d - f x b c d))
    (h2 : ∀ x y l a c d, f a (x + l * (y - x)) c d = f a x c d + l * (f a y c d - f a x c d))
    (h3 : ∀ x y l a b d, f a b (x + l * (y - x)) d = f a b x d + l * (f a b y d - f a b x d))
    (h4 : ∀ x y l a b c, f a b c (x + l * (y - x)) = f a b c x + l * (f a b c y - f a b c x))
    (key : ∀ e t G w : ℤ, (e, t, G, w) ∈ SP.corn4 I → t ≤ 1000000 →
      0 < f ((e : ℝ) / 1000000) ((t : ℝ) / 1000000) ((G : ℝ) / 1000000) ((w : ℝ) / 1000000))
    (hh0 : 0 < I.h0) (hh1 : 0 < I.h1) (_ : S = S)
    (e t G w : ℝ) (e0 : (I.e0 : ℝ) / 1000000 ≤ e) (e1 : e ≤ (I.e1 : ℝ) / 1000000)
    (t0 : 1 - (I.h1 : ℝ) / 1000000 ≤ t) (t1 : t ≤ 1 - (I.h0 : ℝ) / 1000000)
    (G0 : (I.G0 : ℝ) / 1000000 ≤ G) (G1 : G ≤ (I.G1 : ℝ) / 1000000)
    (w0 : (I.w0 : ℝ) / 1000000 ≤ w) (w1 : w ≤ (I.w1 : ℝ) / 1000000) : 0 < f e t G w := by
  have et1 : ((1000000 - I.h1 : ℤ) : ℝ) / 1000000 = 1 - (I.h1 : ℝ) / 1000000 := by
    push_cast; ring
  have et0 : ((1000000 - I.h0 : ℤ) : ℝ) / 1000000 = 1 - (I.h0 : ℝ) / 1000000 := by
    push_cast; ring
  have hw : ∀ w : ℤ, (∀ e t G : ℤ, (e, t, G) ∈ SP.corn I → (e, t, G, w) ∈ SP.corn4 I) →
      0 < f e t G ((w : ℝ) / 1000000) := by
    intro w hmem
    have K : ∀ c ∈ SP.corn I, c ∈ SP.corn I := fun _ h => h
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := all_corn (p := fun c => c ∈ SP.corn I) K
    have k1 := key _ _ _ _ (hmem _ _ _ c1) (by linarith)
    have k2 := key _ _ _ _ (hmem _ _ _ c2) (by linarith)
    have k3 := key _ _ _ _ (hmem _ _ _ c3) (by linarith)
    have k4 := key _ _ _ _ (hmem _ _ _ c4) (by linarith)
    have k5 := key _ _ _ _ (hmem _ _ _ c5) (by linarith)
    have k6 := key _ _ _ _ (hmem _ _ _ c6) (by linarith)
    have k7 := key _ _ _ _ (hmem _ _ _ c7) (by linarith)
    have k8 := key _ _ _ _ (hmem _ _ _ c8) (by linarith)
    rw [et1] at k1 k2 k5 k6
    rw [et0] at k3 k4 k7 k8
    exact corners (f := fun e t G => f e t G ((w : ℝ) / 1000000))
      (fun _ _ _ _ _ => h1 _ _ _ _ _ _) (fun _ _ _ _ _ => h2 _ _ _ _ _ _)
      (fun _ _ _ _ _ => h3 _ _ _ _ _ _) e0 e1 t0 t1 G0 G1 k1 k2 k3 k4 k5 k6 k7 k8
  have p0 := hw I.w0 (fun e t G h => by
    rw [corn4_eq]; exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))
  have p1 := hw I.w1 (fun e t G h => by
    rw [corn4_eq]; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩))
  rcases (w0.trans w1).eq_or_lt with q | q
  · rw [show w = (I.w0 : ℝ) / 1000000 from le_antisymm (by rw [q]; exact w1) w0]; exact p0
  · set a := (I.w0 : ℝ) / 1000000
    set b := (I.w1 : ℝ) / 1000000
    have hl : a + (w - a) / (b - a) * (b - a) = w := by
      rw [div_mul_cancel₀ _ (sub_pos.mpr q).ne']; ring
    have h0 : 0 ≤ (w - a) / (b - a) := div_nonneg (by linarith) (by linarith)
    have h5 : (w - a) / (b - a) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    rw [← hl, h4]
    rcases h0.eq_or_lt with z | z
    · rw [← z]; linarith
    · have := mul_pos z p1
      have := mul_nonneg (sub_nonneg.mpr h5) p0.le
      linarith

/-- What the polynomial part of the checker says at one high vertex. -/
theorem poly_vertex4 {I : IC} {S : SP} {mp : MP} {opts : List Opt} {T0 T : Tr} {v : Fin k} {u w : ℝ}
    (hp : S.polyOK4 I mp opts T0 T = true) (h : VF W I S v u w) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hX : (0 : ℝ) < S.X) (hth : 0 ≤ S.th)
    (hM0 : (S.M0 : ℝ) / 1000000 ≤ missM W v)
    (hM1 : 0 < degH W v → (S.M1 : ℝ) / 1000000 ≤ missM W v)
    (hcut : (S.cutZ I).ev u w ≤ 0) :
    (∀ e t G ω : ℝ, (I.e0 : ℝ) / 1000000 ≤ e → e ≤ (I.e1 : ℝ) / 1000000 →
      1 - (I.h1 : ℝ) / 1000000 ≤ t → t ≤ 1 - (I.h0 : ℝ) / 1000000 →
      (I.G0 : ℝ) / 1000000 ≤ G → G ≤ (I.G1 : ℝ) / 1000000 →
      (I.w0 : ℝ) / 1000000 ≤ ω → ω ≤ (I.w1 : ℝ) / 1000000 →
      0 < rB I S (degH W v) (W.deg v - 1 / 2) e t G ω - mp.na.ev u w / 1000000 *
        rN ((S.r0 : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) e G ω - (mp.ka : ℝ) / 1000000 *
        rD ((S.r0 : ℝ) / 1000000) ((S.s : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) e t G ω) ∧
    (0 < degH W v → ∃ f T1 : ℝ, highT W v ≤ eps W / 2 + f * GVal W + T1 ∧
      ∀ e t G ω : ℝ, (I.e0 : ℝ) / 1000000 ≤ e → e ≤ (I.e1 : ℝ) / 1000000 →
      1 - (I.h1 : ℝ) / 1000000 ≤ t → t ≤ 1 - (I.h0 : ℝ) / 1000000 →
      (I.G0 : ℝ) / 1000000 ≤ G → G ≤ (I.G1 : ℝ) / 1000000 →
      (I.w0 : ℝ) / 1000000 ≤ ω → ω ≤ (I.w1 : ℝ) / 1000000 →
      0 < rB I S (degH W v) (W.deg v - 1 / 2) e t G ω - mp.nb.ev u w / 1000000 *
        rN ((S.r0 : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) e G ω - mp.kb.ev u w / 1000000 *
        rD ((S.r0 : ℝ) / 1000000) ((S.s : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) e t G ω - t *
        (1 + (S.p : ℝ) / 1000000 * (W.deg v - 1 / 2) * (2 * (degH W v - (W.deg v - 1 / 2)) +
          ((I.h1 : ℝ) / 1000000 - 1 / 2 - (S.s : ℝ) / 1000000))) * (e / 2 + f * G + T1)) := by
  simp only [SP.polyOK4, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hop⟩, hT0⟩, hT⟩ := hp
  have hI := h.I
  have hh0 : (0 : ℝ) < I.h0 := by
    have := h.g.h; simp only [IC.cell, val_real] at this; linarith
  have hh0' : 0 < I.h0 := by exact_mod_cast hh0
  have hh1' : 0 < I.h1 := by
    have a := hI.h0; have b := hI.h1; simp only [IC.cell, val_real] at a b
    have : (0 : ℝ) < I.h1 := by linarith
    exact_mod_cast this
  have B0 : InB 0 1 0 1 u w := ⟨one_pos, one_pos, by simpa using hu, by simpa using hu1,
    by simpa using hw, by simpa using hw1⟩
  have hMe := missM_eq W v
  have hA1 : aVal W ≤ (I.h1 : ℝ) / 1000000 - 1 / 2 := by
    have := hI.h1; simp only [IC.cell, val_real] at this; unfold aVal; linarith
  have cL : ∀ M : ℤ, (M : ℝ) / 1000000 ≤ missM W v → (S.cutL I M).ev u w ≤ 0 := by
    intro M hM
    have e : (S.cutL I M).ev u w = 1000000 * ((W.deg v - 1 / 2) - degH W v -
        ((I.h1 : ℝ) / 1000000 - 1 / 2 - (M : ℝ) / 1000000)) := by
      unfold SP.cutL Z2.ev; push_cast; linear_combination h.hY - h.hx
    rw [e]
    have h1 := hM
    rw [hMe] at h1
    linarith
  have at0 : ∀ P : Z2, degH W v = 0 → P.at0.ev u w = P.ev u w := by
    intro P h0
    have : u = 0 := by
      have := h.hx; rw [h0, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hX.ne'
    unfold Z2.at0 Z2.ev; rw [this]; ring
  -- eight corners give the whole cell
  have cA : (∀ c ∈ SP.corn4 I, 0 < (S.aM I mp c).ev u w) →
      ∀ e t G ω : ℝ, (I.e0 : ℝ) / 1000000 ≤ e → e ≤ (I.e1 : ℝ) / 1000000 →
      1 - (I.h1 : ℝ) / 1000000 ≤ t → t ≤ 1 - (I.h0 : ℝ) / 1000000 →
      (I.G0 : ℝ) / 1000000 ≤ G → G ≤ (I.G1 : ℝ) / 1000000 →
      (I.w0 : ℝ) / 1000000 ≤ ω → ω ≤ (I.w1 : ℝ) / 1000000 →
      0 < rB I S (degH W v) (W.deg v - 1 / 2) e t G ω - mp.na.ev u w / 1000000 *
        rN ((S.r0 : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) e G ω - (mp.ka : ℝ) / 1000000 *
        rD ((S.r0 : ℝ) / 1000000) ((S.s : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) e t G ω := by
    intro hc e t G ω e0 e1 t0 t1 G0 G1 w0 w1
    refine corn4_pos (I := I) (S := S) (f := fun e t G ω =>
      rB I S (degH W v) (W.deg v - 1 / 2) e t G ω - mp.na.ev u w / 1000000 *
        rN ((S.r0 : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) e G ω - (mp.ka : ℝ) / 1000000 *
        rD ((S.r0 : ℝ) / 1000000) ((S.s : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) e t G ω)
      (fun _ _ _ _ _ _ => by unfold rB fA rN rD; ring)
      (fun _ _ _ _ _ _ => by unfold rB fA rN rD; ring)
      (fun _ _ _ _ _ _ => by unfold rB fA rN rD; ring)
      (fun _ _ _ _ _ _ => by unfold rB fA rN rD; ring) ?_ hh0' hh1' rfl e t G ω e0 e1 t0 t1
      G0 G1 w0 w1
    intro e t G ω hmem ht
    have h1 := Z2.fdiv_ev (((S.aZw I e t G ω).sub ((mp.na.mul (S.nZ e G ω)).smul 1000000)).sub
      ((S.dZ e t G ω).smul mp.ka)) (d := 1000000000000) (by norm_num) hu hw
    change (S.aM I mp (e, t, G, ω)).ev u w * _ ≤ _ at h1
    have h2 := hc _ hmem
    rw [Z2.sub_ev, Z2.sub_ev, Z2.smul_ev, Z2.smul_ev, Z2.mul_ev, nZ_ev S e G ω h.hx h.hY,
      dZ_ev S e t G ω h.hx h.hY] at h1
    have h3 := aZw_le I S e t G ω ht hth h.hx h.hY
    push_cast at h1
    linarith
  have hx0 : 0 ≤ degH W v := by rw [← hi_nb]; exact nb_nonneg W.G (hi_nn W) v
  rcases hx0.eq_or_lt with hz | hz
  · refine ⟨cA ?_, fun q => absurd hz.symm q.ne'⟩
    obtain ⟨i, n, j, m, B, hh⟩ := T0.run_sound _ _ _ _ hT0 B0
    rcases hh with hh | ⟨-, hh⟩
    · have := gt2_sound B hh
      simp only [Z2.pn] at this
      rw [Z2.split_ev, at0 _ hz.symm] at this
      exact absurd (cL _ hM0) (not_le.mpr this)
    · intro c hc
      have := gt2_sound B (List.all_eq_true.mp hh _ (List.mem_map_of_mem hc))
      simp only [Z2.pn] at this
      rwa [Z2.split_ev, at0 _ hz.symm] at this
  · obtain ⟨i, n, j, m, B, hh⟩ := T.run_sound _ _ _ _ hT B0
    rcases hh with hh | ⟨κ, hh⟩
    · exfalso
      rw [Bool.or_eq_true] at hh
      rcases hh with hh | hh
      · have := gt2_sound B hh
        simp only [Z2.pn] at this
        rw [Z2.split_ev] at this
        exact absurd (cL _ (hM1 hz)) (not_le.mpr this)
      · have := gt2_sound B hh
        simp only [Z2.pn] at this
        rw [Z2.split_ev] at this
        exact absurd hcut (not_le.mpr this)
    · obtain ⟨r, hr, hh⟩ : ∃ r ∈ opts.map fun o => S.ready4 I mp (S.comp I o),
          (((SP.corn4 I).map fun c => (S.aM I mp c).pn).all (gt2 i n j m) && r.ok i n j m) = true := by
        split at hh
        · next r hr => exact ⟨r, List.mem_of_getElem? hr, hh⟩
        · exact absurd hh (by simp)
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr
      rw [Bool.and_eq_true] at hh
      obtain ⟨hAs, hh⟩ := hh
      have hAs' : ∀ c ∈ SP.corn4 I, 0 < (S.aM I mp c).ev u w := by
        intro c hc
        have := gt2_sound B (List.all_eq_true.mp hAs _ (List.mem_map_of_mem hc))
        simp only [Z2.pn] at this
        rwa [Z2.split_ev] at this
      refine ⟨cA hAs', fun _ => ?_⟩
      have ho' := List.all_eq_true.mp hop _ ho
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ho'
      obtain ⟨⟨hside, hph0⟩, hph1⟩ := ho'
      simp only [SP.Ready.ok, SP.ready4, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
        List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at hh
      obtain ⟨⟨⟨hm, hcs⟩, hgap⟩, hpsi⟩ := hh
      have hm1 := ge2_sound B hm
      simp only [Z2.pn] at hm1
      rw [Z2.split_ev, Z2.up_ev, Z1.addc_ev, Z1.smul_ev, h.mL] at hm1
      push_cast at hm1
      have hcs' : ∀ c ∈ (S.comp I o).cs, 0 ≤ c.ev u w := by
        intro c hc
        have := ge2_sound B (hcs c hc)
        simp only [Z2.pn] at this
        rwa [Z2.split_ev] at this
      have hg1 := gt2_sound B hgap
      simp only [Z2.pn] at hg1
      rw [Z2.split_ev] at hg1
      have hB := h.opt o hside hph0 hcs' (by linarith) hg1
      have ht := t0_ge h hu hw (S.comp I o)
      set od := S.comp I o
      refine ⟨(od.ph : ℝ) / 1000000, (S.t0Z od).ev u w / 1000000000000, ?_, ?_⟩
      · unfold Bd at hB; linarith
      set T1 := (S.t0Z od).ev u w / 1000000000000 with hT1
      intro e t G ω e0 e1 t0 t1 G0 G1 w0 w1
      set cc := 1 + (S.p : ℝ) / 1000000 * (W.deg v - 1 / 2) * (2 * (degH W v - (W.deg v - 1 / 2)) +
          ((I.h1 : ℝ) / 1000000 - 1 / 2 - (S.s : ℝ) / 1000000)) with hcc
      have ecz : (S.cz I).ev u w = 1000000000000000000 * cc := by
        have hYY : (S.Yb : ℝ) ^ 2 * w ^ 2 = 1000000000000 * (W.deg v - 1 / 2) ^ 2 := by
          rw [← mul_pow, h.hY]; ring
        have hxY : (S.X : ℝ) * S.Yb * (u * w) =
            1000000000000 * (degH W v * (W.deg v - 1 / 2)) := by
          have : (S.X : ℝ) * S.Yb * (u * w) = (S.X * u) * (S.Yb * w) := by ring
          rw [this, h.hx, h.hY]; ring
        rw [hcc]
        unfold SP.cz Z2.ev
        push_cast
        linear_combination ((S.p : ℝ) * ((I.h1 : ℝ) - 500000 - S.s)) * h.hY +
          (2 * (S.p : ℝ)) * hxY - (2 * (S.p : ℝ)) * hYY
      refine corn4_pos (I := I) (S := S) (f := fun e t G ω =>
        rB I S (degH W v) (W.deg v - 1 / 2) e t G ω - mp.nb.ev u w / 1000000 *
          rN ((S.r0 : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) e G ω - mp.kb.ev u w / 1000000 *
          rD ((S.r0 : ℝ) / 1000000) ((S.s : ℝ) / 1000000) (degH W v) (W.deg v - 1 / 2) e t G ω -
          t * cc * (e / 2 + (od.ph : ℝ) / 1000000 * G + T1))
        (fun _ _ _ _ _ _ => by unfold rB fA rN rD; ring)
        (fun _ _ _ _ _ _ => by unfold rB fA rN rD; ring)
        (fun _ _ _ _ _ _ => by unfold rB fA rN rD; ring)
        (fun _ _ _ _ _ _ => by unfold rB fA rN rD; ring) ?_ hh0' hh1' rfl e t G ω e0 e1 t0 t1
        G0 G1 w0 w1
      intro e t G ω hmem ht
      have h1 := gt4_sound B (hpsi _ hmem)
      simp only [Z4.pn] at h1
      rw [Z4.split_ev, Z4.subl_ev, Z4.comb_ev, ecz, Z2.addc_ev, dZ_ev S e t G ω h.hx h.hY] at h1
      have h2 := Z2.fdiv_ev ((S.aZw I e t G ω).sub ((mp.nb.mul (S.nZ e G ω)).smul 1000000))
        (d := 1000000000000) (by norm_num) hu hw
      change (S.bM I mp (e, t, G, ω)).ev u w * _ ≤ _ at h2
      rw [Z2.sub_ev, Z2.smul_ev, Z2.mul_ev, nZ_ev S e G ω h.hx h.hY] at h2
      have h4 := aZw_le I S e t G ω ht hth h.hx h.hY
      have h3 : (S.t0Z od).ev u w = 1000000000000 * T1 := by rw [hT1]; ring
      rw [h3] at h1
      push_cast at h1 h2
      linarith

end DHK4.Shoulder
