module

public import DHK4.Shoulder.Opt3B

/-! Soundness of the version-3 sign leaf. -/

@[expose] public section

namespace DHK4.Shoulder

open DenseHalfK4Free DHK4.Cover DHK4.Cover.Parts
open scoped BigOperators

variable {k : ℕ} {W : WeightedK4Free k}

theorem all_corn {I : IC} {p : ℤ × ℤ × ℤ → Prop} (h : ∀ c ∈ SP.corn I, p c) :
    p (I.e0, 1000000 - I.h1, I.G0) ∧ p (I.e0, 1000000 - I.h1, I.G1) ∧
    p (I.e0, 1000000 - I.h0, I.G0) ∧ p (I.e0, 1000000 - I.h0, I.G1) ∧
    p (I.e1, 1000000 - I.h1, I.G0) ∧ p (I.e1, 1000000 - I.h1, I.G1) ∧
    p (I.e1, 1000000 - I.h0, I.G0) ∧ p (I.e1, 1000000 - I.h0, I.G1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h _ (by simp [SP.corn])

/-- The first form in real terms. -/
noncomputable def rA (I : IC) (S : SP) (x Y e t G : ℝ) : ℝ :=
  fA ((S.aU : ℝ) / 1000000000000) ((S.pl : ℝ) / 1000000) ((S.q : ℝ) / 1000000)
    ((S.z : ℝ) / 1000000) ((S.al : ℝ) / 1000000) ((S.be : ℝ) / 1000000) ((S.mu : ℝ) / 1000000)
    ((S.th : ℝ) / 1000000)
    ((2 * ((S.al : ℝ) / 1000000) + (S.mu : ℝ) / 1000000 * ((I.h0 : ℝ) / 1000000 - 1 / 2 +
        (S.s : ℝ) / 1000000) - 2 * ((S.th : ℝ) / 1000000) * ((S.pl : ℝ) / 1000000)) *
      ((if 0 ≤ 2 * S.al * 1000000 + S.mu * (I.h0 - 500000 + S.s) - 2 * S.th * S.pl then I.w0
        else I.w1 : ℤ) : ℝ) / 1000000) x Y e t G

theorem a12_le (I : IC) (S : SP) (e t G : ℤ) (ht : t ≤ 1000000) (hth : 0 ≤ S.th) {u w x Y : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hx : (S.X : ℝ) * u = 1000000 * x) (hY : (S.Yb : ℝ) * w = 1000000 * Y) :
    (S.a12 I (e, t, G)).ev u w / 1000000000000 ≤
      rA I S x Y ((e : ℝ) / 1000000) ((t : ℝ) / 1000000) ((G : ℝ) / 1000000) := by
  have h1 := Z2.fdiv_ev (S.aZ I e t G) (d := 1000000000000) (by norm_num) hu hw
  change (S.a12 I (e, t, G)).ev u w * _ ≤ _ at h1
  have h2 : (S.aZ I e t G).ev u w ≤ 1000000000000000000000000 *
      rA I S x Y ((e : ℝ) / 1000000) ((t : ℝ) / 1000000) ((G : ℝ) / 1000000) := by
    have hth' : (0 : ℝ) ≤ S.th := by exact_mod_cast hth
    have ht' : (t : ℝ) ≤ 1000000 := by exact_mod_cast ht
    have hr : 0 ≤ (S.th : ℝ) * ((1000000 - (t : ℝ)) * (1000000000000 * FVal / 4 - 2904739919)) :=
      mul_nonneg hth' (mul_nonneg (by linarith) (by rw [F_eq]; norm_num))
    have e1 : 1000000000000000000000000 *
        rA I S x Y ((e : ℝ) / 1000000) ((t : ℝ) / 1000000) ((G : ℝ) / 1000000) -
        (S.aZ I e t G).ev u w =
        (S.th : ℝ) * ((1000000 - (t : ℝ)) * (1000000000000 * FVal / 4 - 2904739919)) := by
      unfold rA fA SP.aZ Z2.ev
      push_cast
      generalize ((if 0 ≤ 2 * S.al * 1000000 + S.mu * (I.h0 - 500000 + S.s) - 2 * S.th * S.pl
        then (I.w0 : ℝ) else (I.w1 : ℝ))) = ω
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
  push_cast at h1
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- The rounded upper bound for the part of `highT` that does not depend on the corner. -/
theorem t0_ge {I : IC} {S : SP} {v : Fin k} {u w : ℝ} (h : VF W I S v u w) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (o : SP.OD) :
    -(FVal * (1 - (degH W v + (o.ph : ℝ) / 1000000 * degL W v)) ^ 2) -
      o.sv.ev u w / 1000000000000000000000000000000 ≤ (S.t0Z o).ev u w / 1000000000000 := by
  unfold SP.t0Z
  rw [Z2.smul_ev]
  have h1 := Z2.fdiv_ev (((((S.mL o.ph).smul (-1)).addc 1000000000000).mul
    (((S.mL o.ph).smul (-1)).addc 1000000000000)).smul 151000000 |>.add (o.sv.smul 12996))
    (d := 12996000000000000000000) (by norm_num) hu hw
  rw [Z2.add_ev, Z2.smul_ev, Z2.smul_ev, Z2.mul_ev, Z1.addc_ev, Z1.smul_ev, h.mL] at h1
  push_cast at h1 ⊢
  rw [F_eq]
  set f0 := (Z2.fdiv _ _).ev u w
  linarith

theorem highT_zero (v : Fin k) (h : degH W v = 0) : highT W v = 0 := by
  have h1 : highT W v ≤ degH W v * 1 := by
    refine highT_le_x W (fun u => ?_) v
    have : W.deg u ≤ 1 := by
      unfold WeightedK4Free.deg
      rw [← W.w_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      split_ifs
      · exact le_rfl
      · exact W.w_nonneg z
    linarith
  rw [h, zero_mul] at h1
  exact le_antisymm h1 (highT_nn W v)

/-- What the polynomial part of the checker says at one high vertex. -/
theorem poly_vertex {I : IC} {S : SP} {opts : List Opt} {T0 T : Tr} {v : Fin k} {u w : ℝ}
    (hp : S.polyOK I opts T0 T = true) (h : VF W I S v u w) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hX : (0 : ℝ) < S.X) (hth : 0 ≤ S.th)
    (hM0 : (S.M0 : ℝ) / 1000000 ≤ missM W v)
    (hM1 : 0 < degH W v → (S.M1 : ℝ) / 1000000 ≤ missM W v)
    (hcut : (S.cutZ I).ev u w ≤ 0) :
    (∀ e t G : ℝ, (I.e0 : ℝ) / 1000000 ≤ e → e ≤ (I.e1 : ℝ) / 1000000 →
      1 - (I.h1 : ℝ) / 1000000 ≤ t → t ≤ 1 - (I.h0 : ℝ) / 1000000 →
      (I.G0 : ℝ) / 1000000 ≤ G → G ≤ (I.G1 : ℝ) / 1000000 →
      0 < rA I S (degH W v) (W.deg v - 1 / 2) e t G) ∧
    (0 < degH W v → ∃ f T1 : ℝ, highT W v ≤ eps W / 2 + f * GVal W + T1 ∧
      ∀ e t G : ℝ, (I.e0 : ℝ) / 1000000 ≤ e → e ≤ (I.e1 : ℝ) / 1000000 →
      1 - (I.h1 : ℝ) / 1000000 ≤ t → t ≤ 1 - (I.h0 : ℝ) / 1000000 →
      (I.G0 : ℝ) / 1000000 ≤ G → G ≤ (I.G1 : ℝ) / 1000000 →
      0 < rA I S (degH W v) (W.deg v - 1 / 2) e t G - t *
        (1 + (S.p : ℝ) / 1000000 * (W.deg v - 1 / 2) * (2 * (degH W v - (W.deg v - 1 / 2)) +
          ((I.h1 : ℝ) / 1000000 - 1 / 2 - (S.s : ℝ) / 1000000))) * (e / 2 + f * G + T1)) := by
  simp only [SP.polyOK, Bool.and_eq_true] at hp
  obtain ⟨⟨hop, hT0⟩, hT⟩ := hp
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
  have cA : (∀ c ∈ SP.corn I, 0 < (S.a12 I c).ev u w) →
      ∀ e t G : ℝ, (I.e0 : ℝ) / 1000000 ≤ e → e ≤ (I.e1 : ℝ) / 1000000 →
      1 - (I.h1 : ℝ) / 1000000 ≤ t → t ≤ 1 - (I.h0 : ℝ) / 1000000 →
      (I.G0 : ℝ) / 1000000 ≤ G → G ≤ (I.G1 : ℝ) / 1000000 →
      0 < rA I S (degH W v) (W.deg v - 1 / 2) e t G := by
    intro hc e t G e0 e1 t0 t1 G0 G1
    have key : ∀ e t G : ℤ, t ≤ 1000000 → 0 < (S.a12 I (e, t, G)).ev u w →
        0 < rA I S (degH W v) (W.deg v - 1 / 2) ((e : ℝ) / 1000000) ((t : ℝ) / 1000000)
          ((G : ℝ) / 1000000) := fun e t G ht hp =>
      lt_of_lt_of_le (div_pos hp (by norm_num)) (a12_le I S e t G ht hth hu hw h.hx h.hY)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := all_corn hc
    have et1 : ((1000000 - I.h1 : ℤ) : ℝ) / 1000000 = 1 - (I.h1 : ℝ) / 1000000 := by
      push_cast; ring
    have et0 : ((1000000 - I.h0 : ℤ) : ℝ) / 1000000 = 1 - (I.h0 : ℝ) / 1000000 := by
      push_cast; ring
    have k1 := key _ _ _ (by linarith) c1
    have k2 := key _ _ _ (by linarith) c2
    have k3 := key _ _ _ (by linarith) c3
    have k4 := key _ _ _ (by linarith) c4
    have k5 := key _ _ _ (by linarith) c5
    have k6 := key _ _ _ (by linarith) c6
    have k7 := key _ _ _ (by linarith) c7
    have k8 := key _ _ _ (by linarith) c8
    rw [et1] at k1 k2 k5 k6
    rw [et0] at k3 k4 k7 k8
    exact corners (f := rA I S (degH W v) (W.deg v - 1 / 2))
      (fun _ _ _ _ _ => by unfold rA fA; ring) (fun _ _ _ _ _ => by unfold rA fA; ring)
      (fun _ _ _ _ _ => by unfold rA fA; ring) e0 e1 t0 t1 G0 G1 k1 k2 k3 k4 k5 k6 k7 k8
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
    · obtain ⟨r, hr, hh⟩ : ∃ r ∈ opts.map fun o => S.ready I (S.comp I o),
          (((SP.corn I).map fun c => (S.a12 I c).pn).all (gt2 i n j m) && r.ok i n j m) = true := by
        split at hh
        · next r hr => exact ⟨r, List.mem_of_getElem? hr, hh⟩
        · exact absurd hh (by simp)
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr
      rw [Bool.and_eq_true] at hh
      obtain ⟨hAs, hh⟩ := hh
      have hAs' : ∀ c ∈ SP.corn I, 0 < (S.a12 I c).ev u w := by
        intro c hc
        have := gt2_sound B (List.all_eq_true.mp hAs _ (List.mem_map_of_mem hc))
        simp only [Z2.pn] at this
        rwa [Z2.split_ev] at this
      refine ⟨cA hAs', fun _ => ?_⟩
      have ho' := List.all_eq_true.mp hop _ ho
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ho'
      obtain ⟨⟨hside, hph0⟩, hph1⟩ := ho'
      simp only [SP.Ready.ok, SP.ready, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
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
      intro e t G e0 e1 t0 t1 G0 G1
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
      have key : ∀ e t G : ℤ, t ≤ 1000000 → (e, t, G) ∈ SP.corn I →
          0 < rA I S (degH W v) (W.deg v - 1 / 2) ((e : ℝ) / 1000000) ((t : ℝ) / 1000000)
            ((G : ℝ) / 1000000) - (t : ℝ) / 1000000 * cc * ((e : ℝ) / 1000000 / 2 +
              (od.ph : ℝ) / 1000000 * ((G : ℝ) / 1000000) + T1) := by
        intro e t G ht hc
        have h1 := gt4_sound B (hpsi _ hc)
        simp only [Z4.pn] at h1
        rw [Z4.split_ev, Z4.comb_ev, ecz, Z2.addc_ev] at h1
        push_cast at h1
        have h2 := a12_le I S e t G ht hth hu hw h.hx h.hY
        have h3 : (S.t0Z od).ev u w = 1000000000000 * T1 := by rw [hT1]; ring
        rw [h3] at h1
        linarith
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := all_corn (I := I) (p := fun c => c ∈ SP.corn I)
        fun _ hc => hc
      have et1 : ((1000000 - I.h1 : ℤ) : ℝ) / 1000000 = 1 - (I.h1 : ℝ) / 1000000 := by
        push_cast; ring
      have et0 : ((1000000 - I.h0 : ℤ) : ℝ) / 1000000 = 1 - (I.h0 : ℝ) / 1000000 := by
        push_cast; ring
      have k1 := key _ _ _ (by linarith) c1
      have k2 := key _ _ _ (by linarith) c2
      have k3 := key _ _ _ (by linarith) c3
      have k4 := key _ _ _ (by linarith) c4
      have k5 := key _ _ _ (by linarith) c5
      have k6 := key _ _ _ (by linarith) c6
      have k7 := key _ _ _ (by linarith) c7
      have k8 := key _ _ _ (by linarith) c8
      rw [et1] at k1 k2 k5 k6
      rw [et0] at k3 k4 k7 k8
      exact corners (f := fun e t G => rA I S (degH W v) (W.deg v - 1 / 2) e t G -
          t * cc * (e / 2 + (od.ph : ℝ) / 1000000 * G + T1))
        (fun _ _ _ _ _ => by unfold rA fA; ring) (fun _ _ _ _ _ => by unfold rA fA; ring)
        (fun _ _ _ _ _ => by unfold rA fA; ring) e0 e1 t0 t1 G0 G1 k1 k2 k3 k4 k5 k6 k7 k8

end DHK4.Shoulder
