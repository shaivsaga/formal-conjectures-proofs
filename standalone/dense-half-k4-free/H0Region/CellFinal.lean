module

public import H0Region.CellSound

/-! # From an accepted split tree to the exclusion of real graphs -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

/-- The final linear form is nonnegative in the cell. -/
theorem fin_sound {r : Row ℝ} {c : Box ℝ} {p : Par ℝ} {j DS DB DJ RS RB RJ E E2 e h th t : ℝ}
    (G : GeoOK c p j DS DB DJ E E2) (Ed : EdgeOK r c p h DS DB DJ RS RB RJ E e) (hS : 0 ≤ DS) (hB : 0 ≤ DB) (hE : 0 ≤ E)
    (g0 : c.g0 ≤ E) (hSlo : 0 ≤ p.Slo) (hSS : p.Slo ≤ p.Shi) (hx : p.x ≤ Xf th h (eo h))
    (hS1 : ∃ S, (S = p.Slo ∨ S = p.Shi) ∧ Xf th h (eo h) + S * (e - eo h) ≤ Xf th h e)
    (ht : 0 < t) (hom : 2 * p.w * (1 + p.nu) ≤ p.om * t) (e0 : 0 ≤ e) (hR0 : 0 ≤ RS + RB + RJ)
    (T : (fm6 r c p).holds) :
    0 ≤ Xf th h e + e * (DS + DB + DJ - E - (p.piS * DS + p.piB * DB + p.piJ * DJ)) + p.w0 * (e * E)
      - p.w * (2 * e / t) * (RS + RB + RJ) * (1 + p.nu) := by
  simp only [fm6, fin, Fm.holds] at T
  push_cast at T
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, ⟨m1, f1⟩, ⟨m2, f2⟩⟩ := T
  have dJ := G.DJ0
  -- payment for the hub edges
  have hpay : p.w * (2 * e / t) * (RS + RB + RJ) * (1 + p.nu) ≤ e * (p.om * (DS * r.qb + DB * p.rB + DJ * p.rJ)) := by
    have a1 : p.w * (2 * e / t) * (RS + RB + RJ) * (1 + p.nu) = 2 * p.w * (1 + p.nu) * (e * (RS + RB + RJ)) / t := by ring
    rw [a1, div_le_iff₀ ht]
    have a2 := mul_le_mul_of_nonneg_right hom (mul_nonneg e0 hR0)
    have a3 : RS + RB + RJ ≤ DS * r.qb + DB * p.rB + DJ * p.rJ := by linarith only [Ed.RS, Ed.RB, Ed.RJ]
    have a4 := mul_le_mul_of_nonneg_left a3 (mul_nonneg (mul_nonneg t1 ht.le) e0)
    linarith only [a2, a4]
  set bS := 1 - p.piS - p.om * r.qb with hbS
  set bB := 1 - p.piB - p.om * p.rB with hbB
  set bJ := 1 - p.piJ - p.om * p.rJ with hbJ
  set e1 := eo h + (DS * (p.vr0 - p.eS) + DB * (p.vr0 - p.eB) + DJ * (p.vr0 - p.eJ)) - p.vr1 * p.vr1 * E with he1
  set B := DS * bS + DB * bB + DJ * bJ + (p.w0 - 1) * E with hBd
  have hBlow : -p.Slo ≤ B := by
    have a1 := mul_le_mul_of_nonneg_left (by linarith only [t5, hbS] : -p.bn ≤ bS) hS
    have a2 := mul_le_mul_of_nonneg_left (by linarith only [t6, hbB] : -p.bn ≤ bB) hB
    have a3 := mul_le_mul_of_nonneg_left (by linarith only [t7, hbJ] : -p.bn ≤ bJ) dJ
    have a4 := mul_le_mul_of_nonneg_left (by linarith only [t4] : -p.bw ≤ p.w0 - 1) hE
    have a5 := mul_le_mul_of_nonneg_left G.Db t2
    have a6 := mul_le_mul_of_nonneg_left Ed.Eb t3
    linarith only [a1, a2, a3, a4, a5, a6, t8, hBd]
  obtain ⟨S, hSc, hSe⟩ := hS1
  have hSB : 0 ≤ S + B := by rcases hSc with h' | h' <;> rw [h'] <;> linarith only [hBlow, hSS]
  have hS0 : 0 ≤ S := by rcases hSc with h' | h' <;> rw [h'] <;> linarith only [hSlo, hSS]
  have hmain := mul_nonneg hSB (sub_nonneg.mpr Ed.low)
  -- the linear form for the slope `S`
  have hlin : ∀ mu, 0 ≤ mu →
      0 ≤ p.x + min ((min ((p.w0 - 1) * p.elo) ((p.w0 - 1) * p.eh2) - S * (p.vr1 * p.vr1)) * c.g0)
          ((min ((p.w0 - 1) * p.elo) ((p.w0 - 1) * p.eh2) - S * (p.vr1 * p.vr1)) * p.Eb) + mu * p.dlo
        + min 0 (min (S * (p.vr0 - p.eS) + min (p.elo * bS) (p.eh2 * bS) - mu)
            (S * (p.vr0 - p.eB) + min (p.elo * bB) (p.eh2 * bB) - mu)) * p.DH
        + min ((S * (p.vr0 - p.eJ) + min (p.elo * bJ) (p.eh2 * bJ) - mu) * p.DJl)
            ((S * (p.vr0 - p.eJ) + min (p.elo * bJ) (p.eh2 * bJ) - mu) * p.DJh) →
      0 ≤ p.x + S * (e1 - eo h) + e1 * B := by
    intro mu hmu hf
    set z := min ((p.w0 - 1) * p.elo) ((p.w0 - 1) * p.eh2) - S * (p.vr1 * p.vr1) with hz
    set aS := S * (p.vr0 - p.eS) + min (p.elo * bS) (p.eh2 * bS) - mu with haS
    set aB := S * (p.vr0 - p.eB) + min (p.elo * bB) (p.eh2 * bB) - mu with haB
    set aJ := S * (p.vr0 - p.eJ) + min (p.elo * bJ) (p.eh2 * bJ) - mu with haJ
    have mS := min_end (b := bS) Ed.elo Ed.eh2
    have mB := min_end (b := bB) Ed.elo Ed.eh2
    have mJ := min_end (b := bJ) Ed.elo Ed.eh2
    have mE := min_end (b := p.w0 - 1) Ed.elo Ed.eh2
    rw [mul_comm p.elo (p.w0 - 1), mul_comm p.eh2 (p.w0 - 1)] at mE
    have k1 : min (z * c.g0) (z * p.Eb) ≤ z * E := by
      have := min_end (b := z) g0 Ed.Eb
      rwa [mul_comm c.g0, mul_comm p.Eb, mul_comm E] at this
    have k2 := mul_le_mul_of_nonneg_left Ed.dlo hmu
    have k3 : min 0 (min aS aB) * p.DH ≤ aS * DS + aB * DB := by
      have n0 : min 0 (min aS aB) ≤ 0 := min_le_left _ _
      have n1 : min 0 (min aS aB) ≤ aS := (min_le_right _ _).trans (min_le_left _ _)
      have n2 : min 0 (min aS aB) ≤ aB := (min_le_right _ _).trans (min_le_right _ _)
      have a1 := mul_le_mul_of_nonpos_left G.DH n0
      have a2 := mul_le_mul_of_nonneg_right n1 hS
      have a3 := mul_le_mul_of_nonneg_right n2 hB
      linarith only [a1, a2, a3]
    have k4 : min (aJ * p.DJl) (aJ * p.DJh) ≤ aJ * DJ := by
      have := min_end (b := aJ) G.DJl G.DJh
      rwa [mul_comm p.DJl, mul_comm p.DJh, mul_comm DJ] at this
    have k5 := mul_le_mul_of_nonneg_right mS hS
    have k6 := mul_le_mul_of_nonneg_right mB hB
    have k7 := mul_le_mul_of_nonneg_right mJ dJ
    have k8 := mul_le_mul_of_nonneg_right mE hE
    have e2 : p.x + S * (e1 - eo h) + e1 * B
        = p.x + (S * (p.vr0 - p.eS) * DS + e1 * bS * DS) + (S * (p.vr0 - p.eB) * DB + e1 * bB * DB)
          + (S * (p.vr0 - p.eJ) * DJ + e1 * bJ * DJ) + (e1 * (p.w0 - 1) * E - S * (p.vr1 * p.vr1) * E) := by
      rw [hBd]; nth_rw 1 [he1]; ring
    rw [e2]
    linarith only [hf, k1, k2, k3, k4, k5, k6, k7, k8, hz, haS, haB, haJ,
      (by rw [hz]; ring : z * E = min ((p.w0 - 1) * p.elo) ((p.w0 - 1) * p.eh2) * E - S * (p.vr1 * p.vr1) * E),
      (by rw [haS]; ring : aS * DS = S * (p.vr0 - p.eS) * DS + min (p.elo * bS) (p.eh2 * bS) * DS - mu * DS),
      (by rw [haB]; ring : aB * DB = S * (p.vr0 - p.eB) * DB + min (p.elo * bB) (p.eh2 * bB) * DB - mu * DB),
      (by rw [haJ]; ring : aJ * DJ = S * (p.vr0 - p.eJ) * DJ + min (p.elo * bJ) (p.eh2 * bJ) * DJ - mu * DJ)]
  have hfin : 0 ≤ p.x + S * (e1 - eo h) + e1 * B := by
    rcases hSc with h' | h'
    · rw [← h'] at f1; exact hlin _ m1 f1
    · rw [← h'] at f2; exact hlin _ m2 f2
  have e3 : e * (DS + DB + DJ - E - (p.piS * DS + p.piB * DB + p.piJ * DJ)) + p.w0 * (e * E)
      - e * (p.om * (DS * r.qb + DB * p.rB + DJ * p.rJ)) = e * B := by
    rw [hBd, hbS, hbB, hbJ]; ring
  linarith only [hpay, hmain, hSe, hx, hfin, e3]

variable {k : ℕ} {W : WeightedK4Free k}

/-- The scalar facts of a `State`. -/
theorem base_of_state (hF : W.FailsStrict (cExt : ℝ)) {q1 js : ℝ} (st : State W q1 js) {r : Row ℝ}
    (hjq : js < q1) (hjs : 0 ≤ js) (hh : 1 / 2 < st.S.h) (hh1 : st.S.h < 1) (a0 : r.A0 ≤ W.lam) (a1 : W.lam ≤ r.A1)
    (hd : W.lam * (1 - W.lam) - W.vMass ≤ r.dl) (hu : W.uMass ≤ r.u) (hu1 : r.u ≤ 1 / 100) (hqa : r.qa ≤ st.q) (hqb : st.q ≤ r.qb) :
    Base r st.S.h st.j st.q st.N st.eJ st.DS st.DB st.DJ st.dJ st.dH st.RS st.RB st.RJ st.S.E st.S.E2 st.S.e := by
  have hl : W.lam = st.S.h + st.j := by linarith [st.hh]
  have hD := st.hD
  have hC := st.S.massC
  have hr0 : ∀ x, 0 ≤ st.S.r0 x := fun x => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (st.S.Z0 z) (nb_nonneg W.G st.S.Z0 z)) (by split_ifs <;> norm_num)
  refine { A0 := by linarith, A1 := by linarith, q0 := by linarith [st.hq1], qa := hqa, qb := hqb, j00 := st.j0,
           N0 := st.N0, eJ0 := st.eJ0, DS0 := st.DS0, DB0 := st.DB0, E0 := st.S.E0, E20 := st.S.E20, e0 := st.S.e0,
           hDJ := st.hDJ, hN := st.hN, hX := st.hX, heJ := st.heJ, hDH := ?_, hu := by rw [st.hu]; exact hu,
           hE2 := st.hE2, dJ1 := st.dJ1, dJ2 := st.dJ2, dJ3 := st.dJ3, dH1 := st.dH1, RS1 := st.RS1, RB1 := st.RB1,
           RB2 := st.RB2, RJ1 := st.RJ1, RJ2 := st.RJ2, eU := ?_, sA := ?_, lE := ?_, DM := ?_ }
  · have := st.hDH; rw [← hl]; linarith
  · have := mantel st.S.R st.S.C0 st.S.tri
    rw [hC] at this; change ee st.S.R st.S.C ≤ _ at this
    unfold Cut.e; linarith
  · -- the split `C + (v / h) Z`
    obtain ⟨M0, hM0, hFM⟩ := hF
    have hc : (cExt : ℝ) = 425 / 6498 := by norm_num [cExt]
    rw [hc] at hM0
    set h := st.S.h with hhd
    have hpos : 0 < h := by linarith
    set s := (h - 1 / 2) / h with hs
    have hsh : s * h = h - 1 / 2 := by rw [hs]; field_simp
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
    have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hrest : (fun v => W.w v - (st.S.C v + s * st.S.Z v)) = fun v => (1 - s) * st.S.Z v := by
      funext v; rw [← st.S.sum v]; ring
    have hx := WeightedK4Free.FailsAt.profile hFM (x := fun v => st.S.C v + s * st.S.Z v)
      (fun v => add_nonneg (st.S.C0 v) (mul_nonneg hs0 (st.S.Z0 v)))
      (fun v => by
        have := mul_nonneg (sub_nonneg.mpr hs1) (st.S.Z0 v)
        rw [← st.S.sum v]; linarith)
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hC]; change 1 - h + s * h = 1 / 2; rw [hsh]; ring)
    rw [hrest, side_val, ee_smul] at hx
    have hE1 : (1 - s) ^ 2 * ee W.G st.S.Z ≤ 425 / 6498 := by
      have b0 : 0 ≤ ee W.G st.S.Z := st.S.E0
      have b1 : ee W.G st.S.Z ≤ 1 / 100 := by
        have h1 := st.hu; have h2 := st.N0; have h3 := st.eJ0
        change ee W.G st.S.Z + st.N + st.eJ = W.uMass at h1; linarith
      have b2 : (1 - s) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hmax : M0 ≤ ee st.S.R st.S.C + (ee W.G st.S.C - ee st.S.R st.S.C) + s ^ 2 * st.S.E
        + s * (st.S.h * ∑ v, st.S.C v - ∑ v, st.S.C v * st.S.M v) := by
      rcases le_max_iff.mp hx with h' | h'
      · exact h'
      · linarith
    rw [hC] at hmax
    change M0 ≤ st.S.e + st.S.E2 + s ^ 2 * st.S.E + s * (h * (1 - h) - st.S.D) at hmax
    rw [hD] at hmax
    have hk : h ^ 2 * (425 / 6498) ≤ h ^ 2 * (st.S.e + st.S.E2 + s ^ 2 * st.S.E + s * (h * (1 - h) - (st.DS + st.DB + st.DJ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg h)
    have e1 : h ^ 2 * (st.S.e + st.S.E2 + s ^ 2 * st.S.E + s * (h * (1 - h) - (st.DS + st.DB + st.DJ)))
        = h ^ 2 * (st.S.e + st.S.E2) + (s * h) ^ 2 * st.S.E + (s * h) * h * (h * (1 - h) - (st.DS + st.DB + st.DJ)) := by ring
    rw [e1, hsh] at hk
    linarith
  · have h1 := st.S.lemmaE
    have h2 : st.S.T0 ≤ (1 - st.S.h) * ∑ x, st.S.C x * st.S.r0 x := by
      unfold Cut.T0; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have a1 := nb_le_mass st.S.R st.S.C0 x
      rw [hC] at a1
      have := mul_le_mul_of_nonneg_right a1 (mul_nonneg (st.S.C0 x) (hr0 x))
      linarith
    rw [st.hR] at h2
    have h3 : st.RS + st.RB + st.RJ ≤ st.q * (st.DS + st.DB + st.DJ) := by linarith [st.RS1, st.RB1, st.RJ1]
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ 1 - st.S.h)
    linarith
  · rw [← hD, ← hC]; unfold Cut.D; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (st.S.C0 x)
    have := nb_nonneg W.G st.S.Z0 x; unfold Cut.M; linarith

end DenseHalfK4Free.H0R.Cell
