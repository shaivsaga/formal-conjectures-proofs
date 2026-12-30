module

public import H0Region.CellFinal
public import H0Region.PieceDefs

/-! # The H0-region theorem from accepted pieces -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

variable {k : ℕ} {W : WeightedK4Free k}

theorem val_q20 (n : ℕ) : val (q20 n) = (n : ℝ) / 1048576 := by
  change (((n : ℕ) : ℤ) : ℝ) / 2 ^ 20 = _; norm_num

theorem leaf_sound (hF : W.FailsStrict (cExt : ℝ)) {q1 js : ℝ} (st : State W q1 js) {r : Row Dy} {c : Box Dy} {T : ℕ}
    {p : Par Dy} (B : Base r.toR st.S.h st.j st.q st.N st.eJ st.DS st.DB st.DJ st.dJ st.dH st.RS st.RB st.RJ
      st.S.E st.S.E2 st.S.e)
    (X : InBox c.toR st.S.h st.j st.N (st.DS + st.DB + st.DJ) st.S.E) (hl : leafChk r c T p = true) : False := by
  have F : Facts r.toR c.toR st.S.h st.j st.q st.N st.eJ st.DS st.DB st.DJ st.dJ st.dH st.RS st.RB st.RJ
      st.S.E st.S.E2 st.S.e := { toInBox := X, toBase := B }
  unfold leafChk at hl
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hl
  obtain ⟨h1, hl⟩ := hl
  have G := geo con_ok F (fm1_toR con r c p ▸ chk_holds _ h1)
  have hD0 : 0 ≤ st.DS + st.DB + st.DJ := by linarith only [F.DS0, F.DB0, G.DJ0]
  rcases hl with hv | ⟨h2, hl⟩
  · have hv := chk_holds _ hv
    simp only [vac1, Fm.toR, Fm.holds, val_nat] at hv
    push_cast at hv
    rcases hv with hv | hv | hv | hv
    · linarith only [hv, (show _ ≤ val p.DH from G.DH), F.DS0, F.DB0]
    · linarith only [hv, (show _ ≤ val p.Db from G.Db), (show val c.d0 ≤ _ from F.d0)]
    · linarith only [hv, (show _ ≤ val p.Db from G.Db), (show val p.DJl ≤ _ from G.DJl), F.DS0, F.DB0]
    · linarith only [hv, (show _ ≤ val p.Eb0 from G.Eb0), (show val c.g0 ≤ _ from F.g0)]
  have Ed := edge con_ok F G (fm2_toR con r c p ▸ chk_holds _ h2)
  rcases hl with hv | hl
  · have hv := chk_holds _ hv
    simp only [vac2, Fm.toR, Fm.holds] at hv
    rcases hv with hv | hv
    · linarith only [hv, (show _ ≤ val p.Eb from Ed.Eb), (show val c.g0 ≤ _ from F.g0)]
    · linarith only [hv, (show _ ≤ val p.Db from G.Db), (show val p.dlo ≤ _ from Ed.dlo)]
  obtain ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, hx⟩ := hl
  have hbr := brOK con_ok F G Ed (fm3_toR con r c p ▸ chk_holds _ h3)
  have T4 : (fm4 con.toR r.toR c.toR T p.toR).holds := fm4_toR con r c p T ▸ chk_holds _ h4
  have T5 : (fm5 con.toR c.toR T p.toR).holds := fm5_toR con c p T ▸ chk_holds _ h5
  have T6 : (fm6 r.toR c.toR p.toR).holds := fm6_toR r c p ▸ chk_holds _ h6
  have hh0 : 1 / 2 < val c.h0 := G.hh
  have h34 : 4 * val c.h1 ≤ 3 := G.h34
  obtain ⟨hT0, hT23, hX⟩ := xOK_sound hx hh0 h34
  have hh : 1 / 2 < st.S.h := hh0.trans_le F.h0
  have hh1 : st.S.h ≤ 3 / 4 := by linarith only [h34, (show _ ≤ val c.h1 from F.h1)]
  have ht : 0 < 1 - st.S.h := by linarith only [hh1]
  have hTr : (0:ℝ) < T := by exact_mod_cast hT0
  have hTr2 : (T:ℝ) ≤ 23 := by exact_mod_cast hT23
  have helo : p.toR.elo ≤ st.S.e := Ed.elo.trans Ed.low
  have he : 0 < st.S.e := Ed.elo0.trans_le helo
  have hsl := slopes con_ok hT0 hT23 F.h0 F.h1 G.hh G.h34 helo Ed.elo0 F.eU Ed.eL Ed.eH T5
  have hSl : 0 ≤ p.toR.Slo ∧ p.toR.Slo ≤ p.toR.Shi := by
    simp only [fm5, Fm.holds] at T5
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, u1, u2⟩ := T5
    push_cast at u2; exact ⟨u2, u1⟩
  simp only [fm4, Fm.holds] at T4
  push_cast at T4
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12⟩ := T4
  have th1 : 1 - st.S.h ≤ 1 - c.toR.h0 := by linarith only [F.h0]
  have hR0 : 0 ≤ st.RS + st.RB + st.RJ := by
    rw [← st.hR]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (st.S.C0 x) (Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (st.S.Z0 z) (nb_nonneg W.G st.S.Z0 z)) (by split_ifs <;> norm_num))
  have hw0 : 0 ≤ p.toR.w := u7.trans u8
  have hRb : st.RS + st.RB + st.RJ ≤ r.toR.qb * p.toR.Db := by
    have a1 : st.RS + st.RB + st.RJ ≤ st.q * (st.DS + st.DB + st.DJ) := by linarith only [F.RS1, F.RB1, F.RJ1]
    exact a1.trans (mul_le_mul F.qb G.Db hD0 (F.q0.le.trans F.qb))
  have hSD : st.S.D = st.DS + st.DB + st.DJ := st.hD
  have hDh : st.S.D ≤ st.S.h := by rw [hSD]; linarith only [F.DM, mul_self_nonneg st.S.h]
  have hm := master hF st.S (th := (T:ℝ) / 23) (al := p.toR.al) (κ := p.toR.ka) (ν := p.toR.nu) (w := p.toR.w)
    (w0 := p.toR.w0) (R1 := st.RS + st.RB + st.RJ) hh (by linarith only [hh1]) hDh (hSD ▸ hbr) he (by positivity)
    ((div_le_one (by norm_num)).mpr hTr2) u1
    (by linarith only [mul_le_mul_of_nonneg_left th1 u1.le, u2, helo]) u3 u4
    (by linarith only [mul_le_mul_of_nonneg_right th1 u1.le, u5]) (by linarith only [th1, u6]) hw0 u7 u8 u9
    (by
      have a1 := mul_le_mul_of_nonneg_left Ed.Eb hw0
      have a2 : p.toR.nu * (8 * p.toR.al ^ 2 * (T / 23)) * 23 = p.toR.nu * (8 * (p.toR.al * p.toR.al) * T) := by ring
      linarith only [a1, a2, u10])
    st.hr st.hR
    (by
      have a1 := mul_le_mul_of_nonneg_left hRb (mul_self_nonneg p.toR.w)
      have a2 : (p.toR.w - p.toR.w0) * (16 * p.toR.al ^ 2 * (T / 23) * p.toR.ka) * 23
        = (p.toR.w - p.toR.w0) * (16 * (p.toR.al * p.toR.al) * T * p.toR.ka) := by ring
      linarith only [a1, a2, u11])
  have hom0 : 0 ≤ p.toR.om := by simp only [fm6, Fm.holds] at T6; have := T6.1; push_cast at this; exact this
  have hf := fin_sound (th := (T:ℝ) / 23) (t := 1 - st.S.h) G Ed F.DS0 F.DB0 F.E0 F.g0 hSl.1 hSl.2
    (hX st.S.h F.h0 F.h1) hsl ht
    (u12.trans (mul_le_mul_of_nonneg_left (by linarith only [F.h1]) hom0)) he.le hR0 T6
  rw [hSD] at hm
  unfold Xf at hf
  linarith only [hm, hf]

theorem fnat_eq {β : Type} (n : ℕ) (f : ℕ → β) : fnat n f = f n := by cases n <;> rfl
theorem force_eq {β : Type} (a : Dy) (f : Dy → β) : force a f = f a := by
  obtain ⟨n, e⟩ := a; cases n <;> simp only [force, fnat_eq]
theorem mkPar_ex {r : Row Dy} {c : Box Dy} {T : ℕ} {w l P pb ka x mu1 mu2 : Dy} {K : Par Dy → Bool}
    (h : mkPar r c T w l P pb ka x mu1 mu2 K = true) : ∃ p, K p = true := by
  unfold mkPar at h; simp only [force_eq] at h; exact ⟨_, h⟩

theorem tree_sound (hF : W.FailsStrict (cExt : ℝ)) {q1 js : ℝ} (st : State W q1 js) {r : Row Dy} (hq : val r.qa ≤ 1 / 2)
    (B : Base r.toR st.S.h st.j st.q st.N st.eJ st.DS st.DB st.DJ st.dJ st.dH st.RS st.RB st.RJ
      st.S.E st.S.E2 st.S.e) :
    ∀ (t : Tree) (c : Box Dy), chk r t c = true →
      InBox c.toR st.S.h st.j st.N (st.DS + st.DB + st.DJ) st.S.E → False := by
  intro t
  induction t with
  | emp =>
    intro c h X
    exact empty_ok { toInBox := X, toBase := B } hq (fmE_toR r c ▸ chk_holds _ h)
  | leaf T w l P pb ka x mu1 mu2 =>
    intro c h X
    simp only [chk, force_eq] at h
    obtain ⟨p, hp⟩ := mkPar_ex h
    exact leaf_sound hF st B X hp
  | node i m a b iha ihb =>
    intro c h X
    match i, h with
    | 0, h =>
      simp only [chk, Bool.and_eq_true] at h
      rcases le_total st.S.h (val (q20 m)) with hc | hc
      · exact iha _ h.1 ⟨X.h0, hc, X.j0, X.j1, X.d0, X.d1, X.b0, X.b1, X.g0, X.g1, X.jz⟩
      · exact ihb _ h.2 ⟨hc, X.h1, X.j0, X.j1, X.d0, X.d1, X.b0, X.b1, X.g0, X.g1, X.jz⟩
    | 1, h =>
      simp only [chk, Bool.and_eq_true] at h
      rcases le_total st.j (val (q20 m)) with hc | hc
      · exact iha _ h.1 ⟨X.h0, X.h1, X.j0, hc, X.d0, X.d1, X.b0, X.b1, X.g0, X.g1, X.jz⟩
      · exact ihb _ h.2 ⟨X.h0, X.h1, hc, X.j1, X.d0, X.d1, X.b0, X.b1, X.g0, X.g1, X.jz⟩
    | 2, h =>
      simp only [chk, Bool.and_eq_true] at h
      rcases le_total (st.DS + st.DB + st.DJ) (val (q20 m)) with hc | hc
      · exact iha _ h.1 ⟨X.h0, X.h1, X.j0, X.j1, X.d0, hc, X.b0, X.b1, X.g0, X.g1, X.jz⟩
      · exact ihb _ h.2 ⟨X.h0, X.h1, X.j0, X.j1, hc, X.d1, X.b0, X.b1, X.g0, X.g1, X.jz⟩
    | 3, h =>
      simp only [chk, Bool.and_eq_true] at h
      by_cases hc : val (q20 m) * st.j ≤ st.N
      · exact ihb _ h.2 ⟨X.h0, X.h1, X.j0, X.j1, X.d0, X.d1, hc, X.b1, X.g0, X.g1, X.jz⟩
      · push Not at hc
        refine iha _ h.1 ⟨X.h0, X.h1, X.j0, X.j1, X.d0, X.d1, X.b0, hc.le, X.g0, X.g1, fun h0 => ?_⟩
        rw [h0, mul_zero] at hc; exact absurd st.N0 (not_le.mpr hc)
    | (n + 4), h =>
      simp only [chk, Bool.and_eq_true] at h
      rcases le_total st.S.E (val (q20 m)) with hc | hc
      · exact iha _ h.1 ⟨X.h0, X.h1, X.j0, X.j1, X.d0, X.d1, X.b0, X.b1, X.g0, hc, X.jz⟩
      · exact ihb _ h.2 ⟨X.h0, X.h1, X.j0, X.j1, X.d0, X.d1, X.b0, X.b1, hc, X.g1, X.jz⟩

/-- An accepted piece excludes every graph in its part of the H0 region. -/
theorem piece_sound (P : Piece) (h0 : P.side = true) (h1 : P.ok1 = true) (h2 : P.ok2 = true)
    (hF : W.FailsStrict (cExt : ℝ)) (a0 : (P.A0 : ℝ) / 1048576 ≤ W.lam) (a1 : W.lam ≤ (P.A1 : ℝ) / 1048576)
    (hd : W.lam * (1 - W.lam) - W.vMass ≤ (P.dl : ℝ) / 1048576) (hu : W.uMass ≤ (P.u : ℝ) / 1048576) : False := by
  simp only [Piece.side, Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := h0
  have s1 : 0 < P.js := Nat.le_of_ble_eq_true s1
  have s2 : P.js < P.q1 := Nat.le_of_ble_eq_true s2
  have s3 : P.q1 ≤ 524288 := Nat.le_of_ble_eq_true s3
  have s4 : 524288 + P.js < P.A0 := Nat.le_of_ble_eq_true s4
  have s5 : P.A1 ≤ 786432 := Nat.le_of_ble_eq_true s5
  have s6 : P.u ≤ 8192 := Nat.le_of_ble_eq_true s6
  have r1 : (0:ℝ) < P.js := by exact_mod_cast s1
  have r2 : (P.js:ℝ) < P.q1 := by exact_mod_cast s2
  have r4 : (524288:ℝ) + P.js < P.A0 := by exact_mod_cast s4
  have r5 : (P.A1:ℝ) ≤ 786432 := by exact_mod_cast s5
  have r6 : (P.u:ℝ) ≤ 8192 := by exact_mod_cast s6
  obtain ⟨st⟩ := exists_state W (q1 := (P.q1 : ℝ) / 1048576) (js := (P.js : ℝ) / 1048576) (by positivity)
    (by linarith) (by linarith) (by linarith)
  have hh := st.hh; have hj := st.hj; have hj0 := st.j0
  have hS : 1 / 2 < st.S.h := by linarith
  have hS1 : st.S.h < 1 := by linarith
  have hbase : ∀ qa qb : ℕ, (qa : ℝ) / 1048576 ≤ st.q → st.q ≤ (qb : ℝ) / 1048576 →
      Base (P.row qa qb).toR st.S.h st.j st.q st.N st.eJ st.DS st.DB st.DJ st.dJ st.dH st.RS st.RB st.RJ
        st.S.E st.S.E2 st.S.e := fun qa qb ha hb =>
    base_of_state hF st (by linarith) (by positivity) hS hS1 (by simpa [Row.toR, Piece.row, val_q20] using a0)
      (by simpa [Row.toR, Piece.row, val_q20] using a1) (by simpa [Row.toR, Piece.row, val_q20] using hd)
      (by simpa [Row.toR, Piece.row, val_q20] using hu)
      (by simp only [Row.toR, Piece.row, val_q20]; linarith) (by simpa [Row.toR, Piece.row, val_q20] using ha)
      (by simpa [Row.toR, Piece.row, val_q20] using hb)
  have hbox : ∀ j0 : ℕ, (j0 : ℝ) / 1048576 ≤ st.j → j0 ≤ P.js →
      InBox (P.box j0).toR st.S.h st.j st.N (st.DS + st.DB + st.DJ) st.S.E := by
    intro j0 hj1 hj2
    have e1 : ((P.A0 - P.js : ℕ) : ℝ) = P.A0 - P.js := Nat.cast_sub (by omega)
    have hA : P.A0 ≤ P.A1 := by
      have : (P.A0:ℝ) ≤ P.A1 := by have := a0.trans a1; linarith
      exact_mod_cast this
    have e2 : ((P.A1 - j0 : ℕ) : ℝ) = P.A1 - j0 := Nat.cast_sub (by omega)
    have b1 := (hbase P.q1 (P.q1 + 1048576) (st.hq1) (by
      have : st.q ≤ 1 + (P.q1 : ℝ) / 1048576 := by
        rcases st.hreg with h | h
        · linarith
        · have hjp : 0 < st.j := by rw [h]; positivity
          have : st.q * st.j ≤ 1 / 2 * st.j := by linarith [st.hX, st.hN2]
          have := le_of_mul_le_mul_right this hjp
          have : (0:ℝ) ≤ (P.q1 : ℝ) / 1048576 := by positivity
          linarith
      push_cast; linarith))
    have hDM := b1.DM; have hE := b1.hu
    have hE' : st.S.E ≤ (P.u : ℝ) / 1048576 := by
      have : (P.row P.q1 (P.q1 + 1048576)).toR.u = (P.u : ℝ) / 1048576 := val_q20 _
      rw [this] at hE; linarith [st.N0, st.eJ0]
    have hD1 : st.DS + st.DB + st.DJ ≤ 1 := by nlinarith [mul_self_nonneg st.S.h]
    have hD0 : 0 ≤ st.DS + st.DB + st.DJ := by rw [← st.hD]; exact st.S.D0
    constructor <;> simp only [Box.toR, Piece.box, val_q20]
    · rw [e1]; linarith
    · rw [e2]; linarith
    · exact hj1
    · exact hj
    · simpa using hD0
    · norm_num; exact hD1
    · simpa using st.N0
    · norm_num; linarith [st.hN]
    · simpa using st.S.E0
    · norm_num; linarith
    · intro _; norm_num
  rcases st.hreg with hq | hj'
  · refine tree_sound hF st ?_ (hbase P.q1 P.q1 st.hq1 hq.le) P.t1 (P.box 0) h1 (hbox 0 (by simpa using hj0) (Nat.zero_le _))
    simp only [Piece.row, val_q20]
    have : (P.q1:ℝ) ≤ 524288 := by exact_mod_cast s3
    linarith
  · have hjp : 0 < st.j := by rw [hj']; positivity
    have hq2 : st.q ≤ 1 / 2 := by
      have : st.q * st.j ≤ 1 / 2 * st.j := by linarith [st.hX, st.hN2]
      exact le_of_mul_le_mul_right this hjp
    have key : ∀ (L : List (ℕ × Tree)) (qa : ℕ), (qa : ℝ) / 1048576 ≤ st.q → chk2 P qa L = true → False := by
      intro L
      induction L with
      | nil =>
        intro qa ha h
        have h3 : 524288 < qa := Nat.le_of_ble_eq_true h
        have h4 : (524288:ℝ) < qa := by exact_mod_cast h3
        linarith
      | cons e L ih =>
        obtain ⟨qb, t⟩ := e
        intro qa ha h
        simp only [chk2, Bool.and_eq_true] at h
        obtain ⟨⟨h3, h4⟩, h5⟩ := h
        rcases le_total st.q ((qb : ℝ) / 1048576) with hb | hb
        · refine tree_sound hF st ?_ (hbase qa qb ha hb) t (P.box P.js) h4 (hbox P.js hj'.ge le_rfl)
          simp only [Piece.row, val_q20]
          have : (qa:ℝ) ≤ 524288 := by exact_mod_cast Nat.le_of_ble_eq_true h3
          linarith
        · exact ih qb hb h5
    exact key P.t2 P.q1 st.hq1 h2

end DenseHalfK4Free.H0R.Cell
