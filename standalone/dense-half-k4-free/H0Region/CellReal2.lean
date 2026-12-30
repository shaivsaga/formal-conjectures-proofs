module

public import H0Region.CellReal

/-! # Soundness of the leaf test over `ℝ`: ring edge mass, bridge condition, spectral constants, slopes -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

/-- Ring edge mass of the pure join at hub mass `h`. -/
noncomputable def eo (h : ℝ) : ℝ := 425 / 6498 - (1 - h) * (h - 1 / 2)

structure EdgeOK (r : Row ℝ) (c : Box ℝ) (p : Par ℝ) (h DS DB DJ RS RB RJ E e : ℝ) : Prop where
  eL : p.eL ≤ eo h
  eH : eo h ≤ p.eH
  vr0 : 0 ≤ p.vr0
  low : eo h + (DS * (p.vr0 - p.eS) + DB * (p.vr0 - p.eB) + DJ * (p.vr0 - p.eJ)) - p.vr1 * p.vr1 * E ≤ e
  elo : p.elo ≤ eo h + (DS * (p.vr0 - p.eS) + DB * (p.vr0 - p.eB) + DJ * (p.vr0 - p.eJ)) - p.vr1 * p.vr1 * E
  eh2 : eo h + (DS * (p.vr0 - p.eS) + DB * (p.vr0 - p.eB) + DJ * (p.vr0 - p.eJ)) - p.vr1 * p.vr1 * E ≤ p.eh2
  elo0 : 0 < p.elo
  Eb : E ≤ p.Eb
  dlo : p.dlo ≤ DS + DB + DJ
  RS : RS ≤ r.qb * DS
  RB : RB ≤ p.rB * DB
  RJ : RJ ≤ p.rJ * DJ

theorem edge {K : Con ℝ} (hK : ConOK K) {r : Row ℝ} {c : Box ℝ} {p : Par ℝ}
    {h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e : ℝ}
    (F : Facts r c h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e) (G : GeoOK c p j DS DB DJ E E2)
    (T : (fm2 K r c p).holds) : EdgeOK r c p h DS DB DJ RS RB RJ E e := by
  simp only [fm2, Fm.holds, hK.hf] at T
  push_cast at T
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20⟩ := T
  have heS := G.eS0; have heB := G.eB0; have heJ := G.eJ0
  have f1 := F.h0; have f2 := F.h1; have f11 := F.DS0; have f12 := F.DB0; have f13 := G.DJ0; have E0 := F.E0
  have g1 := G.hh; have g2 := G.h34; have g3 := G.Db; have e0 := F.e0
  have hh : 0 < h := by linarith
  have cL := hK.cL; have cH := hK.cH
  have hEL : p.eL ≤ eo h := by
    unfold eo; linarith [mul_nonneg (sub_nonneg.mpr f2) (by linarith : (0:ℝ) ≤ 3 / 2 - h - c.h1)]
  have hEH : eo h ≤ p.eH := by
    unfold eo; linarith [mul_nonneg (sub_nonneg.mpr f1) (by linarith : (0:ℝ) ≤ 3 / 2 - h - c.h0)]
  -- `vr0 ≤ (h - 1/2) / h ≤ vr1`
  have hv0 : p.vr0 * h ≤ h - 1 / 2 := by
    linarith [mul_nonneg (sub_nonneg.mpr t2) (sub_nonneg.mpr f1)]
  have hv1 : h - 1 / 2 ≤ p.vr1 * h := by
    linarith [mul_nonneg (sub_nonneg.mpr t4) (sub_nonneg.mpr f2)]
  have hv1n : 0 ≤ p.vr1 := by
    have : 0 * h ≤ p.vr1 * h := by linarith
    exact le_of_mul_le_mul_right this hh
  have hD : 0 ≤ DS + DB + DJ := by linarith only [f11, f12, f13]
  -- the split `C + (v/h) Z`
  have hsA := F.sA
  have hlow1 : eo h + p.vr0 * (DS + DB + DJ) - p.vr1 * p.vr1 * E - E2 ≤ e := by
    have k1 : p.vr0 * (DS + DB + DJ) * h ^ 2 ≤ (h - 1 / 2) * h * (DS + DB + DJ) := by
      have := mul_le_mul_of_nonneg_right hv0 (mul_nonneg hh.le hD); linarith only [this]
    have k2 : (h - 1 / 2) ^ 2 * E ≤ p.vr1 * p.vr1 * E * h ^ 2 := by
      have := mul_self_le_mul_self (by linarith : (0:ℝ) ≤ h - 1 / 2) hv1
      have := mul_le_mul_of_nonneg_right this E0; linarith only [this]
    have k3 : h ^ 2 * (p.vr0 * (DS + DB + DJ) - p.vr1 * p.vr1 * E) ≤ h ^ 2 * (e + E2 - eo h) := by
      unfold eo; linarith only [k1, k2, hsA]
    have := le_of_mul_le_mul_left k3 (by positivity : 0 < h ^ 2); linarith
  have hlow : eo h + (DS * (p.vr0 - p.eS) + DB * (p.vr0 - p.eB) + DJ * (p.vr0 - p.eJ)) - p.vr1 * p.vr1 * E ≤ e := by
    have := G.E2; linarith
  have hdf : -(p.Db * p.df) ≤ DS * (p.vr0 - p.eS) + DB * (p.vr0 - p.eB) + DJ * (p.vr0 - p.eJ) := by
    have k1 := mul_le_mul_of_nonneg_left (by linarith : p.eS - p.vr0 ≤ p.df) f11
    have k2 := mul_le_mul_of_nonneg_left (by linarith : p.eB - p.vr0 ≤ p.df) f12
    have k3 := mul_le_mul_of_nonneg_left (by linarith : p.eJ - p.vr0 ≤ p.df) f13
    have k4 := mul_le_mul_of_nonneg_right g3 t8
    linarith
  have hvv : 0 ≤ p.vr1 * p.vr1 := mul_self_nonneg _
  have hel0 : p.el0 ≤ e := by
    have := mul_le_mul_of_nonneg_left G.Eb0 hvv; linarith
  have h1h : 1 - h ≤ 1 - c.h0 := by linarith
  have hqb0 : 0 ≤ q := F.q0.le
  have hDq : (1 - h) * (q * (DS + DB + DJ)) ≤ r.qb * (1 - c.h0) * (DS + DB + DJ) := by
    have k1 : q * (DS + DB + DJ) ≤ r.qb * (DS + DB + DJ) := mul_le_mul_of_nonneg_right F.qb hD
    have k2 := mul_le_mul h1h k1 (mul_nonneg hqb0 hD) (by linarith)
    linarith
  have hEb : E ≤ p.Eb := by
    rcases t14 with t | t
    · exact G.Eb0.trans t
    · have k1 : p.el0 * E ≤ e * E := mul_le_mul_of_nonneg_right hel0 E0
      have k2 : r.qb * (1 - c.h0) * (DS + DB + DJ) ≤ r.qb * (1 - c.h0) * p.Db :=
        mul_le_mul_of_nonneg_left g3 (mul_nonneg (hqb0.trans F.qb) (by linarith))
      have k3 : p.el0 * E ≤ p.el0 * p.Eb := by have := F.lE; linarith
      exact le_of_mul_le_mul_left k3 t12
  have helo : p.elo ≤ eo h + (DS * (p.vr0 - p.eS) + DB * (p.vr0 - p.eB) + DJ * (p.vr0 - p.eJ)) - p.vr1 * p.vr1 * E := by
    have := mul_le_mul_of_nonneg_left hEb hvv; linarith
  have hv01 : p.vr0 ≤ p.vr1 := by
    have : p.vr0 * h ≤ p.vr1 * h := hv0.trans hv1
    exact le_of_mul_le_mul_right this hh
  refine ⟨hEL, hEH, t1, hlow, helo, ?_, t15, hEb, ?_, ?_, ?_, ?_⟩
  · have k1 := mul_nonneg f11 heS; have k2 := mul_nonneg f12 heB; have k3 := mul_nonneg f13 heJ
    have k4 := mul_le_mul g3 hv01 t1 (hD.trans g3)
    have k5 := mul_nonneg hvv E0
    linarith
  · rcases t17 with t | t | t
    · exact t.trans F.d0
    · have := G.DJl; linarith
    · have k1 : c.g0 * p.elo ≤ E * e := by
        have := F.g0
        rcases le_total 0 c.g0 with h' | h'
        · exact mul_le_mul this (helo.trans hlow) t15.le E0
        · have := mul_nonpos_of_nonpos_of_nonneg h' t15.le; have := mul_nonneg E0 e0; linarith
      have k2 := F.lE
      have k3 : p.dlo * (r.qb * (1 - c.h0)) ≤ (DS + DB + DJ) * (r.qb * (1 - c.h0)) := by linarith
      have hq3 : 0 < r.qb * (1 - c.h0) := mul_pos (F.q0.trans_le F.qb) (by linarith)
      exact le_of_mul_le_mul_right k3 hq3
  · exact F.RS1.trans (mul_le_mul_of_nonneg_right F.qb f11)
  · rcases t19 with t | t
    · exact F.RB1.trans (mul_le_mul_of_nonneg_right (F.qb.trans t) f12)
    · have k1 : RB * h ≤ p.rB * DB * h := by
        have a1 := F.RB2
        have a2 : 6 * E ≤ p.rB * h := by
          have hrB : 0 ≤ p.rB := by
            have : 0 * c.h0 ≤ p.rB * c.h0 := by linarith
            exact le_of_mul_le_mul_right this (by linarith)
          have := mul_le_mul_of_nonneg_left f1 hrB; linarith
        have := mul_le_mul_of_nonneg_right a2 f12; linarith
      exact le_of_mul_le_mul_right k1 hh
  · rcases t20 with t | t
    · exact F.RJ1.trans (mul_le_mul_of_nonneg_right (F.qb.trans t) f13)
    · have hrJ : 0 ≤ p.rJ := by
        have : 0 * p.g ≤ p.rJ * p.g := by linarith
        exact le_of_mul_le_mul_right this G.g0
      have a1 := F.RJ2
      have a2 : 2 * E * j ≤ p.rJ * p.g * j := mul_le_mul_of_nonneg_right (by linarith) F.j00
      have a3 := mul_le_mul_of_nonneg_left G.g hrJ
      linarith

end DenseHalfK4Free.H0R.Cell
