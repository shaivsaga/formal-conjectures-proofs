module

public import H0Region.CellReal2

/-! # Soundness of the leaf test over `ℝ`: bridge condition, slopes, final linear form, Lemma X -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

/-- One class of the bridge test, interpolated between the two ends of a `D`-interval. -/
theorem interp {A B a b D g l : ℝ} (ha : a ≤ D) (hb : D ≤ b) (hza : 0 < A + B * a) (hzb : 0 < A + B * b)
    (ta : l * l * a ≤ 4 * g * (A + B * a)) (tb : l * l * b ≤ 4 * g * (A + B * b)) :
    0 < A + B * D ∧ l * l * D ≤ 4 * g * (A + B * D) := by
  constructor
  · rcases le_total 0 B with h | h
    · linarith only [mul_le_mul_of_nonneg_left ha h, hza]
    · linarith only [mul_le_mul_of_nonpos_left hb h, hzb]
  · have := lin_le (k := -(4 * g * A)) (s := l * l - 4 * g * B) (B := 0) ha hb (by linarith only [ta]) (by linarith only [tb])
    linarith only [this]

theorem br_core {K E2 D h Pi A c2 z DS DB DJ lS lB lJ gS gB gJ : ℝ} (hD : D = DS + DB + DJ) (hS : 0 ≤ DS) (hB : 0 ≤ DB)
    (hJ : 0 ≤ DJ) (hz : 0 < z) (hzc : z ≤ c2) (hA : DS * gS + DB * gB + DJ * gJ ≤ A)
    (hg : 0 ≤ DS * gS + DB * gB + DJ * gJ) (hL0 : 0 ≤ 4 * K * E2 + D * (h - D))
    (hL : 4 * K * E2 + D * (h - D) ≤ DS * lS + DB * lB + DJ * lJ) (tS : lS * lS * D ≤ 4 * gS * z)
    (tB : lB * lB * D ≤ 4 * gB * z) (tJ : lJ * lJ * D ≤ 4 * gJ * z) (_ : Pi = Pi) :
    (4 * K * E2 + D * (h - D)) ^ 2 ≤ 4 * A * c2 := by
  have h1 := pow_le_pow_left₀ hL0 hL 2
  have h2 : (DS * lS + DB * lB + DJ * lJ) ^ 2 ≤ D * (DS * (lS * lS) + DB * (lB * lB) + DJ * (lJ * lJ)) := by
    have a1 := mul_nonneg (mul_nonneg hS hB) (sq_nonneg (lS - lB))
    have a2 := mul_nonneg (mul_nonneg hS hJ) (sq_nonneg (lS - lJ))
    have a3 := mul_nonneg (mul_nonneg hB hJ) (sq_nonneg (lB - lJ))
    rw [hD]; linarith only [a1, a2, a3]
  have h3 : D * (DS * (lS * lS) + DB * (lB * lB) + DJ * (lJ * lJ)) ≤ 4 * (DS * gS + DB * gB + DJ * gJ) * z := by
    linarith only [mul_le_mul_of_nonneg_left tS hS, mul_le_mul_of_nonneg_left tB hB, mul_le_mul_of_nonneg_left tJ hJ]
  have h4 : 4 * (DS * gS + DB * gB + DJ * gJ) * z ≤ 4 * A * c2 :=
    mul_le_mul (by linarith only [hA]) hzc hz.le (by linarith only [hg, hA])
  exact h1.trans (h2.trans (h3.trans h4))

theorem brOK {K : Con ℝ} (hK : ConOK K) {r : Row ℝ} {c : Box ℝ} {p : Par ℝ}
    {h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e : ℝ}
    (F : Facts r c h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e) (G : GeoOK c p j DS DB DJ E E2)
    (Ed : EdgeOK r c p h DS DB DJ RS RB RJ E e) (T : (fm3 K r c p).holds) :
    BR h (DS + DB + DJ) E E2 (p.piS * DS + p.piB * DB + p.piJ * DJ) := by
  simp only [fm3, tz, Fm.holds] at T
  push_cast at T
  obtain ⟨t1, t2, t2', t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19⟩ := T
  have dS := F.DS0; have dB := F.DB0; have dJ' := G.DJ0; have E0 := F.E0
  have h00 : 0 < c.h0 := by linarith only [G.hh]
  have hsq0 : c.h0 * c.h0 ≤ h ^ 2 := by have := mul_self_le_mul_self h00.le F.h0; linarith only [this]
  have hsq1 : h ^ 2 ≤ c.h1 * c.h1 := by
    have := mul_self_le_mul_self (h00.le.trans F.h0) F.h1; linarith only [this]
  set D := DS + DB + DJ with hD
  have hD0 : 0 ≤ D := by linarith only [dS, dB, dJ', hD]
  have hDb : D ≤ p.Db := G.Db
  have hW : 0 < c.h0 * c.h0 - p.Eb := sub_pos.mpr t1
  have hWK : c.h0 * c.h0 - p.Eb ≤ h ^ 2 - E := by linarith only [hsq0, Ed.Eb]
  have hK0 : 0 < h ^ 2 - E := hW.trans_le hWK
  have hK1 : h ^ 2 - E ≤ c.h1 * c.h1 := by linarith only [hsq1, E0]
  have cpos : ∀ {g pi eps : ℝ}, 0 ≤ g → 4 * g + p.Db ≤ 4 * (c.h0 * c.h0 - p.Eb) * (pi - 2 * eps) → 0 ≤ pi - 2 * eps := by
    intro g pi eps hg ht
    have : 0 ≤ (c.h0 * c.h0 - p.Eb) * (pi - 2 * eps) := by linarith only [hg, ht, hD0, hDb]
    exact nonneg_of_mul_nonneg_right this hW
  have cS := cpos t7 t10; have cB := cpos t8 t11; have cJ := cpos t9 t12
  set Pi := p.piS * DS + p.piB * DB + p.piJ * DJ with hPi
  have hPi2 : DS * (p.piS - 2 * p.eS) + DB * (p.piB - 2 * p.eB) + DJ * (p.piJ - 2 * p.eJ) ≤ Pi - 2 * E2 := by
    linarith only [G.E2, hPi]
  have hs0 : 0 ≤ DS * (p.piS - 2 * p.eS) + DB * (p.piB - 2 * p.eB) + DJ * (p.piJ - 2 * p.eJ) :=
    add_nonneg (add_nonneg (mul_nonneg dS cS) (mul_nonneg dB cB)) (mul_nonneg dJ' cJ)
  have hA : DS * p.gS + DB * p.gB + DJ * p.gJ ≤ (h ^ 2 - E) * (Pi - 2 * E2) - D ^ 2 / 4 := by
    have a1 := mul_le_mul hWK hPi2 hs0 hK0.le
    have a2 := mul_le_mul_of_nonneg_left t10 dS
    have a3 := mul_le_mul_of_nonneg_left t11 dB
    have a4 := mul_le_mul_of_nonneg_left t12 dJ'
    have a5 := mul_le_mul_of_nonneg_left hDb hD0
    have a6 : D * p.Db = DS * p.Db + DB * p.Db + DJ * p.Db := by rw [hD]; ring
    linarith only [a1, a2, a3, a4, a5, a6]
  have hgs : 0 ≤ DS * p.gS + DB * p.gB + DJ * p.gJ :=
    add_nonneg (add_nonneg (mul_nonneg dS t7) (mul_nonneg dB t8)) (mul_nonneg dJ' t9)
  have hPi0 : 0 ≤ Pi := by linarith only [hPi2, hs0, F.E20]
  have hc2 : p.cp + p.hp * D - 4 * (c.h1 * c.h1) * Pi ≤ 4 * (h ^ 2 - E) * (850 / 3249 - Pi) - (h - D) ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_right hK1 hPi0
    have a2 : c.h0 * c.h0 * K.FL ≤ h ^ 2 * (151 / 12996) := mul_le_mul hsq0 hK.FL t2' (sq_nonneg h)
    have hEb0 : 0 ≤ p.Eb := E0.trans Ed.Eb
    have a3 : E * (1 + 4 * (151 / 12996)) ≤ p.Eb * (1 + 4 * K.FH) :=
      mul_le_mul Ed.Eb (by linarith only [hK.FH]) (by norm_num) hEb0
    have a4 := mul_le_mul_of_nonneg_right t3 hD0
    have a5 := mul_le_mul_of_nonneg_left hDb hD0
    have a6 := mul_le_mul_of_nonneg_right F.h0 hD0
    linarith only [a1, a2, a3, a4, a5, a6, t2]
  have hPb : Pi ≤ p.pb * D := by
    have a1 := mul_le_mul_of_nonneg_right t13 dS
    have a2 := mul_le_mul_of_nonneg_right t14 dB
    have a3 := mul_le_mul_of_nonneg_right t15 dJ'
    linarith only [a1, a2, a3, hPi, hD]
  have heS := G.eS0; have heB := G.eB0; have heJ := G.eJ0
  have hPP : Pi ≤ p.P := by
    rcases t16 with t | ⟨t, t'⟩
    · have : 0 ≤ p.pb := by linarith only [t13, cS, heS]
      linarith only [mul_le_mul_of_nonneg_left hDb this, hPb, t]
    · have hJJ : p.piJ * DJ ≤ p.piJ * p.DJh := mul_le_mul_of_nonneg_left G.DJh (by linarith only [cJ, heJ])
      rcases le_total p.piS p.piB with h' | h'
      · have a1 := mul_le_mul_of_nonneg_right h' dS
        have a2 := mul_le_mul_of_nonneg_left G.DH (by linarith only [cB, heB] : 0 ≤ p.piB)
        linarith only [a1, a2, hJJ, t', hPi]
      · have a1 := mul_le_mul_of_nonneg_right h' dB
        have a2 := mul_le_mul_of_nonneg_left G.DH (by linarith only [cS, heS] : 0 ≤ p.piS)
        linarith only [a1, a2, hJJ, t, hPi]
  have hh11 : 0 ≤ c.h1 * c.h1 := mul_self_nonneg _
  -- a common lower bound `z` for `c2`
  obtain ⟨z, hz, hzc, tS, tB, tJ⟩ : ∃ z, 0 < z ∧ z ≤ 4 * (h ^ 2 - E) * (850 / 3249 - Pi) - (h - D) ^ 2 ∧
      p.lS * p.lS * D ≤ 4 * p.gS * z ∧ p.lB * p.lB * D ≤ 4 * p.gB * z ∧ p.lJ * p.lJ * D ≤ 4 * p.gJ * z := by
    by_cases hDs : D < p.Ds
    · have hlt : ¬ p.Ds ≤ p.dlo := by have := Ed.dlo; intro h'; linarith only [this, h', hDs]
      obtain ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩ := t17.resolve_left hlt
      have r1 := interp Ed.dlo hDs.le u0 v0 u1 v1
      have r2 := interp Ed.dlo hDs.le u0 v0 u2 v2
      have r3 := interp Ed.dlo hDs.le u0 v0 u3 v3
      refine ⟨p.cp + (p.hp - 4 * (c.h1 * c.h1) * p.pb) * D, r1.1, ?_, r1.2, r2.2, r3.2⟩
      have := mul_le_mul_of_nonneg_left hPb hh11
      linarith only [this, hc2]
    · push Not at hDs
      obtain ⟨u0, u1, u2, u3⟩ := t18; obtain ⟨v0, v1, v2, v3⟩ := t19
      have r1 := interp hDs hDb u0 v0 u1 v1
      have r2 := interp hDs hDb u0 v0 u2 v2
      have r3 := interp hDs hDb u0 v0 u3 v3
      refine ⟨p.cp - 4 * (c.h1 * c.h1) * p.P + p.hp * D, r1.1, ?_, r1.2, r2.2, r3.2⟩
      have := mul_le_mul_of_nonneg_left hPP hh11
      linarith only [this, hc2]
  have hDh : D ≤ h := by linarith only [F.DM, hD, mul_self_nonneg h]
  refine ⟨hK0, hz.trans_le hzc, ?_⟩
  have hE2 := F.E20
  refine br_core (Pi := Pi) (z := z) hD dS dB dJ' hz hzc hA hgs ?_ ?_ tS tB tJ rfl
  · exact add_nonneg (mul_nonneg (by linarith only [hK0]) hE2) (mul_nonneg hD0 (sub_nonneg.mpr hDh))
  · have a1 : (h ^ 2 - E) * E2 ≤ c.h1 * c.h1 * (p.eS * DS + p.eB * DB + p.eJ * DJ) := mul_le_mul hK1 G.E2 hE2 hh11
    have a2 : D * (h - D) ≤ D * c.h1 := mul_le_mul_of_nonneg_left (by linarith only [F.h1, hD0]) hD0
    have a3 := mul_le_mul_of_nonneg_left t4 dS
    have a4 := mul_le_mul_of_nonneg_left t5 dB
    have a5 := mul_le_mul_of_nonneg_left t6 dJ'
    have a6 : D * c.h1 = DS * c.h1 + DB * c.h1 + DJ * c.h1 := by rw [hD]; ring
    linarith only [a1, a2, a3, a4, a5, a6]

/-- The one-variable part of the final inequality; `th` weights the walk term against Lemma 3. -/
noncomputable def Xf (th h e : ℝ) : ℝ :=
  e * (151 / 12996 + (h - 1 / 2) ^ 2) - 2 * e ^ 2 + th * (8 * e ^ 3 / (1 - h) ^ 2)
    + (1 - th) * (8 / 125 * (1 - h) ^ 4 - 89 / 200 * (2 / 5 * (1 - h) ^ 4 - 2 * e * (1 - h) ^ 2))

theorem convex_max {s a b x k m B : ℝ} (hs : 0 ≤ s) (ha : a ≤ x) (hb : x ≤ b) (h1 : k + m * a + s * (a * a) ≤ B)
    (h2 : k + m * b + s * (b * b) ≤ B) : k + m * x + s * (x * x) ≤ B := by
  have h3 : s * (x * x) ≤ s * ((a + b) * x - a * b) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]) hs
  have := lin_le (k := k - s * (a * b)) (s := m + s * (a + b)) (B := B) ha hb (by linarith only [h1]) (by linarith only [h2])
  linarith only [this, h3]

/-- The chord slope of `Xf` between `eo` and `e` lies in `[Slo, Shi]` on the side where it is needed. -/
theorem slopes {K : Con ℝ} (hK : ConOK K) {c : Box ℝ} {p : Par ℝ} {T : ℕ} (hT : 0 < T) (hT2 : T ≤ 23) {h e o : ℝ}
    (h0 : c.h0 ≤ h) (h1 : h ≤ c.h1) (hh : 1 / 2 < c.h0) (h34 : 4 * c.h1 ≤ 3) (hel : p.elo ≤ e) (hel0 : 0 < p.elo)
    (heU : 4 * e ≤ (1 - h) ^ 2) (oL : p.eL ≤ o) (oH : o ≤ p.eH) (Tt : (fm5 K c T p).holds) :
    ∃ S, (S = p.Slo ∨ S = p.Shi) ∧ Xf (T / 23) h o + S * (e - o) ≤ Xf (T / 23) h e := by
  simp only [fm5, slL, slU, Fm.holds, hK.hf] at Tt
  push_cast at Tt
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, _, _⟩ := Tt
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  have hT23 : (T:ℝ) ≤ 23 := by exact_mod_cast hT2
  have ht : 0 < 1 - h := by linarith only [h1, h34]
  have hu0 : (1 - c.h1) * (1 - c.h1) ≤ (1 - h) ^ 2 := by
    have := mul_self_le_mul_self (by linarith only [h34] : (0:ℝ) ≤ 1 - c.h1) (by linarith only [h1] : 1 - c.h1 ≤ 1 - h)
    linarith only [this]
  have hu1 : (1 - h) ^ 2 ≤ (1 - c.h0) * (1 - c.h0) := by
    have := mul_self_le_mul_self ht.le (by linarith only [h0] : 1 - h ≤ 1 - c.h0); linarith only [this]
  set u := (1 - h) ^ 2 with hu
  have hupos : 0 < u := by rw [hu]; positivity
  set s := 8 * (T / 23 : ℝ) / u with hs
  have hsu : s * u * 23 = 8 * T := by rw [hs]; field_simp
  have hs0 : p.s0 ≤ s := by
    have : p.s0 * (u * 23) ≤ s * (u * 23) := by
      have := mul_le_mul_of_nonneg_left hu1 t1; linarith only [this, t2, hsu]
    exact le_of_mul_le_mul_right this (by positivity)
  have hs1 : s ≤ p.s1 := by
    have hs1n : 0 ≤ p.s1 := by
      have h5 : 0 < p.s1 * ((1 - c.h1) * (1 - c.h1)) * 23 := lt_of_lt_of_le (by positivity) t3
      by_contra hc; push Not at hc
      have : p.s1 * ((1 - c.h1) * (1 - c.h1)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le (mul_self_nonneg _)
      linarith only [this, h5]
    have : s * (u * 23) ≤ p.s1 * (u * 23) := by
      have := mul_le_mul_of_nonneg_left hu0 hs1n; linarith only [this, t3, hsu]
    exact le_of_mul_le_mul_right this (by positivity)
  have hv0 : (c.h0 - 1 / 2) * (c.h0 - 1 / 2) ≤ (h - 1 / 2) ^ 2 := by
    have := mul_self_le_mul_self (by linarith only [hh] : (0:ℝ) ≤ c.h0 - 1 / 2) (by linarith only [h0] : c.h0 - 1 / 2 ≤ h - 1 / 2)
    linarith only [this]
  have hv1 : (h - 1 / 2) ^ 2 ≤ (c.h1 - 1 / 2) * (c.h1 - 1 / 2) := by
    have := mul_self_le_mul_self (by linarith only [hh, h0] : (0:ℝ) ≤ h - 1 / 2) (by linarith only [h1] : h - 1 / 2 ≤ c.h1 - 1 / 2)
    linarith only [this]
  set Sg := 151 / 12996 + (h - 1 / 2) ^ 2 - 2 * (e + o) + s * (e * e + e * o + o * o) + 89 / 100 * ((23 - T) / 23) * u with hSg
  have hchord : Xf (T / 23) h e - Xf (T / 23) h o = Sg * (e - o) := by
    rw [hSg, hs, hu]; unfold Xf; field_simp; ring
  have e0 : 0 ≤ e := hel0.le.trans hel
  have o0 : 0 ≤ o := t5.trans oL
  have h23 : (0:ℝ) ≤ 23 - T := by linarith only [hT23]
  rcases le_total o e with hoe | hoe
  · refine ⟨p.Slo, Or.inl rfl, ?_⟩
    have hlow : p.Slo ≤ Sg := by
      have q1 : 0 ≤ e * e + e * o + o * o := by positivity
      have q2 := mul_le_mul_of_nonneg_right hs0 q1
      have q3 : p.s0 * (2 * p.m * e - p.m * p.m + p.eL * e + p.eL * p.eL) ≤ p.s0 * (e * e + e * o + o * o) := by
        refine mul_le_mul_of_nonneg_left ?_ t1
        have r1 := mul_le_mul_of_nonneg_right oL e0
        have r2 := mul_self_le_mul_self t5 oL
        linarith only [r1, r2, sq_nonneg (e - p.m)]
      have heh : e ≤ p.eh := by linarith only [heU, hu1, t4]
      have q4 := lin_le (k := -(2300 * (K.FL + (c.h0 - 1 / 2) * (c.h0 - 1 / 2) + p.s0 * (p.eL * p.eL) - p.s0 * (p.m * p.m))
          + 89 * (23 - T) * ((1 - c.h1) * (1 - c.h1)) - 2300 * (p.Slo + 2 * p.eH)))
        (s := 2300 * (2 - 2 * p.s0 * p.m - p.s0 * p.eL)) (B := 0) hel heh (by linarith only [t6]) (by linarith only [t7])
      have q5 := mul_le_mul_of_nonneg_left hu0 h23
      rw [hSg]; linarith only [q2, q3, q4, q5, hv0, hK.FL, oH]
    have := mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr hoe)
    linarith only [this, hchord]
  · refine ⟨p.Shi, Or.inr rfl, ?_⟩
    have hup : Sg ≤ p.Shi := by
      have s10 : 0 ≤ p.s1 := le_trans (by rw [hs]; positivity) hs1
      have q1 : 0 ≤ e * e + e * o + o * o := by positivity
      have q2 := mul_le_mul_of_nonneg_right hs1 q1
      have heH : e ≤ p.eH := hoe.trans oH
      set k := K.FH + (c.h1 - 1 / 2) * (c.h1 - 1 / 2) + 89 / 2300 * (23 - T) * ((1 - c.h0) * (1 - c.h0)) with hk
      have corner : ∀ x, p.elo ≤ x → x ≤ p.eH → ∀ y, p.eL ≤ y → y ≤ p.eH →
          k - 2 * (x + y) + p.s1 * (x * x + x * y + y * y) ≤ p.Shi := by
        intro x hx1 hx2 y hy1 hy2
        have inner : ∀ x', (x' = p.elo ∨ x' = p.eH) →
            k - 2 * (x' + y) + p.s1 * (x' * x' + x' * y + y * y) ≤ p.Shi := by
          intro x' hx'
          have := convex_max (k := k - 2 * x' + p.s1 * (x' * x')) (m := -2 + p.s1 * x') (B := p.Shi) s10 hy1 hy2
            (by rcases hx' with h' | h' <;> rw [h', hk] <;> [linarith only [t8]; linarith only [t10]])
            (by rcases hx' with h' | h' <;> rw [h', hk] <;> [linarith only [t9]; linarith only [t11]])
          linarith only [this]
        have := convex_max (k := k - 2 * y + p.s1 * (y * y)) (m := -2 + p.s1 * y) (B := p.Shi) s10 hx1 hx2
          (by linarith only [inner p.elo (Or.inl rfl)]) (by linarith only [inner p.eH (Or.inr rfl)])
        linarith only [this]
      have q3 := corner e hel heH o oL oH
      have q4 := mul_le_mul_of_nonneg_left hu1 h23
      rw [hk] at q3
      rw [hSg]; linarith only [q2, q3, q4, hv1, hK.FH]
    have := mul_le_mul_of_nonneg_right hup (sub_nonneg.mpr hoe)
    linarith only [this, hchord]

theorem min_end {lo hi x b : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) : min (lo * b) (hi * b) ≤ x * b := by
  rcases le_total 0 b with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 h)

/-- **Lemma X**: with weight `7/23` the one-variable part is nonnegative up to `h = 0.578`, with a double zero at `32/57`. -/
theorem lemmaX {h : ℝ} (h1 : 1 / 2 ≤ h) (h2 : h ≤ 578 / 1000) : 0 ≤ Xf (7 / 23) h (eo h) := by
  have ht : 0 < 1 - h := by linarith
  have hq : 0 ≤ 21126067462 / 30348502875 + -3907830193 / 1064859750 * h + 66987458 / 9340875 * h ^ 2
      + -2021827 / 327750 * h ^ 3 + 5677 / 2875 * h ^ 4 := by
    have a1 : 0 ≤ h - 1 / 2 := by linarith
    have a2 : 0 ≤ 578 / 1000 - h := by linarith
    have e : 21126067462 / 30348502875 + -3907830193 / 1064859750 * h + 66987458 / 9340875 * h ^ 2
        + -2021827 / 327750 * h ^ 3 + 5677 / 2875 * h ^ 4 = 96844050687500000 / 561675766717143 * ((h - 1 / 2) ^ 0 * (578 / 1000 - h) ^ 4) + 224423342259125000 / 561675766717143 * ((h - 1 / 2) ^ 1 * (578 / 1000 - h) ^ 3) + 57819912839264500 / 187225255572381 * ((h - 1 / 2) ^ 2 * (578 / 1000 - h) ^ 2) + 45042440675113886 / 561675766717143 * ((h - 1 / 2) ^ 3 * (578 / 1000 - h) ^ 1) + 33885447755269807 / 70209470839642875 * ((h - 1 / 2) ^ 4 * (578 / 1000 - h) ^ 0) := by ring
    rw [e]; positivity
  have e : Xf (7 / 23) h (eo h) = (h - 32 / 57) ^ 2 * (21126067462 / 30348502875 + -3907830193 / 1064859750 * h
      + 66987458 / 9340875 * h ^ 2 + -2021827 / 327750 * h ^ 3 + 5677 / 2875 * h ^ 4) / (1 - h) ^ 2 := by
    unfold Xf eo; field_simp; ring
  rw [e]; positivity

end DenseHalfK4Free.H0R.Cell
