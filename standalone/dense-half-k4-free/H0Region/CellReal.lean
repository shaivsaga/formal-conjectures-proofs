module

public import H0Region.CellDefs
public import H0Region.Master

/-! # Soundness of the leaf test over `ℝ`: geometry and bridge penalty -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

def Fm.holds : Fm ℝ → Prop
  | .le a b => a ≤ b
  | .lt a b => a < b
  | .and p q => p.holds ∧ q.holds
  | .or p q => p.holds ∨ q.holds

theorem lin_le {k s a b x B : ℝ} (ha : a ≤ x) (hb : x ≤ b) (h1 : k + a * s ≤ B) (h2 : k + b * s ≤ B) :
    k + x * s ≤ B := by
  rcases le_total 0 s with h | h
  · have := mul_le_mul_of_nonneg_right hb h; linarith
  · have := mul_le_mul_of_nonpos_right ha h; linarith

/-- Bounds of the constants. -/
structure ConOK (K : Con ℝ) : Prop where
  cL : K.cL ≤ 425 / 6498
  cH : 425 / 6498 ≤ K.cH
  FL : K.FL ≤ 151 / 12996
  FH : 151 / 12996 ≤ K.FH
  hf : K.hf = 1 / 2

/-- The graph lies in the cell. -/
structure InBox (c : Box ℝ) (h j N D E : ℝ) : Prop where
  h0 : c.h0 ≤ h
  h1 : h ≤ c.h1
  j0 : c.j0 ≤ j
  j1 : j ≤ c.j1
  d0 : c.d0 ≤ D
  d1 : D ≤ c.d1
  b0 : c.b0 * j ≤ N
  b1 : N ≤ c.b1 * j
  g0 : c.g0 ≤ E
  g1 : E ≤ c.g1
  jz : j = 0 → 1 / 2 ≤ c.b1

/-- The scalar facts about one graph that do not depend on the cell. -/
structure Base (r : Row ℝ) (h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e : ℝ) : Prop where
  A0 : r.A0 ≤ h + j
  A1 : h + j ≤ r.A1
  q0 : 0 < q
  qa : r.qa ≤ q
  qb : q ≤ r.qb
  j00 : 0 ≤ j
  N0 : 0 ≤ N
  eJ0 : 0 ≤ eJ
  DS0 : 0 ≤ DS
  DB0 : 0 ≤ DB
  E0 : 0 ≤ E
  E20 : 0 ≤ E2
  e0 : 0 ≤ e
  hDJ : DJ = j * h - N
  hN : N ≤ j / 2
  hX : q * j ≤ N + 2 * eJ
  heJ : eJ ≤ j ^ 2 / 3
  hDH : DS + DB + N + 2 * eJ ≤ r.dl + (h + j - 1 / 2) * j
  hu : E + N + eJ ≤ r.u
  hE2 : E2 ≤ eJ + dJ + dH
  dJ1 : (q - j) * dJ ≤ j * (DS + DB)
  dJ2 : dJ ≤ j / 2 - N
  dJ3 : ∀ ρ, (∀ n, q - j ≤ n → n ≤ 1 / 2 → ∀ m, n * m ≤ DS + DB → m ≤ 1 / 2 - n → m ≤ ρ * (h - n)) → dJ ≤ ρ * DJ
  dH1 : ∀ φ ψ, 2 ≤ φ * (h - 1 / 2) → 9 ≤ ψ * (2 * h ^ 2) → dH ≤ φ * (DS * DB) + ψ / 2 * DB ^ 2
  RS1 : RS ≤ q * DS
  RB1 : RB ≤ q * DB
  RB2 : RB * h ≤ 6 * E * DB
  RJ1 : RJ ≤ q * DJ
  RJ2 : RJ ≤ 2 * E * j
  eU : 4 * e ≤ (1 - h) ^ 2
  sA : (h - 1 / 2) * h * (DS + DB + DJ) - (h - 1 / 2) ^ 2 * E
    ≤ h ^ 2 * (e + E2 - (425 / 6498 - (1 - h) * (h - 1 / 2)))
  lE : e * E ≤ (1 - h) * (q * (DS + DB + DJ))
  DM : DS + DB + DJ ≤ (1 - h) * h

/-- The scalar facts about one graph, in one cell. -/
structure Facts (r : Row ℝ) (c : Box ℝ) (h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e : ℝ) : Prop
    extends InBox c h j N (DS + DB + DJ) E, Base r h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e

theorem empty_ok {r : Row ℝ} {c : Box ℝ} {h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e : ℝ}
    (F : Facts r c h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e) (hq : r.qa ≤ 1 / 2) (T : (fmE r c).holds) : False := by
  simp only [fmE, Fm.holds] at T
  push_cast at T
  have a1 := F.h0; have a2 := F.h1; have a3 := F.j0; have a4 := F.j1; have a5 := F.A0; have a6 := F.A1
  have b0 := F.b0; have b1 := F.b1; have hX := F.hX; have heJ := F.heJ; have hu := F.hu; have E0 := F.E0
  have eJ0 := F.eJ0; have j00 := F.j00
  have hqj : r.qa * j ≤ q * j := mul_le_mul_of_nonneg_right F.qa j00
  rcases T with T | T | T | ⟨hj0, T⟩ | ⟨hj0, T⟩
  · linarith
  · linarith
  · rcases j00.eq_or_lt with h0 | hpos
    · have := F.jz h0.symm; linarith
    · have h1 : j * (3 * c.b1 + 2 * c.j1) < j * (3 * r.qa) := mul_lt_mul_of_pos_left T hpos
      have h2 : j * j ≤ j * c.j1 := mul_le_mul_of_nonneg_left a4 j00
      linarith
  · have h2 : 2 * r.u < c.j0 * (r.qa + c.b0) := T
    rcases le_total 0 (r.qa + c.b0) with h | h
    · have := mul_le_mul_of_nonneg_right a3 h; linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hj0 h; have := F.N0; linarith
  · rcases le_total 0 c.b0 with h | h
    · have := mul_le_mul_of_nonneg_right a3 h; linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hj0 h; have := F.N0; linarith

/-- `J`-edges: the pointwise bound for the cost of a vertex of `J`. -/
theorem rho_pt {ρ h0 h n0 ns DH n m : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hh : h0 ≤ h) (hn0 : 0 < n0) (hn : n0 ≤ n)
    (h1 : 1 / 2 - ns ≤ ρ * (h0 - ns)) (h2 : DH ≤ ρ * (n0 * (h0 - n0))) (h3 : DH ≤ ρ * (ns * (h0 - ns)))
    (hm1 : n * m ≤ DH) (hm2 : m ≤ 1 / 2 - n) : m ≤ ρ * (h - n) := by
  have hstep : ρ * (h0 - n) ≤ ρ * (h - n) := mul_le_mul_of_nonneg_left (by linarith) hρ0
  refine le_trans ?_ hstep
  rcases le_total ns n with h | h
  · have := mul_nonneg (sub_nonneg.mpr hρ) (sub_nonneg.mpr h)
    nlinarith
  · have hnpos : 0 < n := hn0.trans_le hn
    have hq : 0 ≤ ρ * ((n - n0) * (ns - n)) := mul_nonneg hρ0 (mul_nonneg (by linarith) (by linarith))
    have h4 : DH ≤ ρ * (n * (h0 - n)) := by
      rcases le_total 0 (h0 - n0 - ns) with h5 | h5
      · have : 0 ≤ ρ * ((n - n0) * (h0 - n0 - ns)) := mul_nonneg hρ0 (mul_nonneg (by linarith) h5)
        nlinarith
      · have : 0 ≤ ρ * ((ns - n) * (n0 + ns - h0)) := mul_nonneg hρ0 (mul_nonneg (by linarith) (by linarith))
        nlinarith
    have h5 : n * m ≤ n * (ρ * (h0 - n)) := by linarith
    exact le_of_mul_le_mul_left h5 hnpos

theorem eps_H {φ ψ l DH DS DB eS eB : ℝ} (hψφ : ψ ≤ 2 * φ) (hψ : 0 ≤ ψ) (hS : 0 ≤ DS) (hB : 0 ≤ DB) (hD : DS + DB ≤ DH)
    (h1 : DH * ((2 * φ - ψ) * (l * l)) ≤ 2 * eS) (h2 : DH * (2 * φ - (2 * φ - ψ) * (2 * l - l * l)) ≤ 2 * eB) :
    φ * (DS * DB) + ψ / 2 * DB ^ 2 ≤ eS * DS + eB * DB := by
  have hr : 0 ≤ 2 * φ - ψ := by linarith
  have g1 : 0 ≤ (2 * φ - ψ) * (l * l) := mul_nonneg hr (mul_self_nonneg l)
  have g2 : 0 ≤ 2 * φ - (2 * φ - ψ) * (2 * l - l * l) := by
    nlinarith [mul_nonneg hr (sq_nonneg (l - 1))]
  have k0 : 0 ≤ (2 * φ - ψ) * (DB - l * (DS + DB)) ^ 2 := mul_nonneg hr (sq_nonneg _)
  have k1 : (DS + DB) * ((2 * φ - ψ) * (l * l)) * DS ≤ 2 * eS * DS :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hD g1).trans h1) hS
  have k2 : (DS + DB) * (2 * φ - (2 * φ - ψ) * (2 * l - l * l)) * DB ≤ 2 * eB * DB :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hD g2).trans h2) hB
  have e : 2 * (φ * (DS * DB) + ψ / 2 * DB ^ 2) + (2 * φ - ψ) * (DB - l * (DS + DB)) ^ 2
      = (DS + DB) * ((2 * φ - ψ) * (l * l)) * DS + (DS + DB) * (2 * φ - (2 * φ - ψ) * (2 * l - l * l)) * DB := by ring
  linarith

/-- What the first group of tests gives. -/
structure GeoOK (c : Box ℝ) (p : Par ℝ) (j DS DB DJ E E2 : ℝ) : Prop where
  DH : DS + DB ≤ p.DH
  Db : DS + DB + DJ ≤ p.Db
  Eb0 : E ≤ p.Eb0
  g : p.g * j ≤ DJ
  g0 : 0 < p.g
  DJl : p.DJl ≤ DJ
  DJh : DJ ≤ p.DJh
  DJ0 : 0 ≤ DJ
  E2 : E2 ≤ p.eS * DS + p.eB * DB + p.eJ * DJ
  hh : 1 / 2 < c.h0
  h34 : 4 * c.h1 ≤ 3
  eS0 : 0 ≤ p.eS
  eB0 : 0 ≤ p.eB
  eJ0 : 0 ≤ p.eJ

/-- First group, part 1: budgets for the missing masses and for `E`. -/
theorem geo1 {r : Row ℝ} {c : Box ℝ} {p : Par ℝ} {h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e : ℝ}
    (F : Facts r c h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e)
    (t4 : 0 ≤ c.j0) (t5 : r.A1 ≤ p.v0m + 1 / 2 ∨ c.h1 + c.j1 ≤ p.v0m + 1 / 2) (t6 : p.ml ≤ r.qa ∨ p.ml ≤ c.b0)
    (t7 : p.nl ≤ c.b0 ∨ 3 * p.nl + 2 * c.j1 ≤ 3 * r.qa)
    (t8 : c.d1 ≤ p.Db ∨ r.dl + c.j0 * (p.v0m + c.h1 - p.ml - p.nl) ≤ p.Db ∧
      r.dl + c.j1 * (p.v0m + c.h1 - p.ml - p.nl) ≤ p.Db)
    (t9 : p.Db ≤ p.DH ∨ r.dl + c.j0 * (p.v0m - p.ml) ≤ p.DH ∧ r.dl + c.j1 * (p.v0m - p.ml) ≤ p.DH)
    (t10 : c.g1 ≤ p.Eb0 ∨ 2 * r.u ≤ 2 * p.Eb0 + c.j0 * (c.b0 + r.qa) ∨ r.u ≤ p.Eb0 + c.j0 * c.b0)
    (hDJ0 : 0 ≤ DJ) :
    p.nl * j ≤ N ∧ DS + DB + DJ ≤ p.Db ∧ DS + DB ≤ p.DH ∧ E ≤ p.Eb0 := by
  have hqj : r.qa * j ≤ q * j := mul_le_mul_of_nonneg_right F.qa F.j00
  have hv0 : h + j - 1 / 2 ≤ p.v0m := by
    rcases t5 with t | t
    · linarith only [t, F.A1]
    · linarith only [t, F.h1, F.j1]
  have hml : p.ml * j ≤ N + 2 * eJ := by
    rcases t6 with t | t
    · linarith only [mul_le_mul_of_nonneg_right t F.j00, hqj, F.hX]
    · linarith only [mul_le_mul_of_nonneg_right t F.j00, F.b0, F.eJ0]
  have hnl : p.nl * j ≤ N := by
    rcases t7 with t | t
    · linarith only [mul_le_mul_of_nonneg_right t F.j00, F.b0]
    · linarith only [mul_le_mul_of_nonneg_right t F.j00, mul_le_mul_of_nonneg_right F.j1 F.j00, F.heJ, F.hX, hqj]
  have hv0j : (h + j - 1 / 2) * j ≤ p.v0m * j := mul_le_mul_of_nonneg_right hv0 F.j00
  have hhj : j * h ≤ j * c.h1 := mul_le_mul_of_nonneg_left F.h1 F.j00
  have hDb : DS + DB + DJ ≤ p.Db := by
    rcases t8 with t | ⟨t, t'⟩
    · exact F.d1.trans t
    · linarith only [lin_le F.j0 F.j1 t t', F.hDH, hv0j, hml, hnl, hhj, F.hDJ]
  refine ⟨hnl, hDb, ?_, ?_⟩
  · rcases t9 with t | ⟨t, t'⟩
    · linarith only [t, hDb, hDJ0]
    · linarith only [lin_le F.j0 F.j1 t t', F.hDH, hv0j, hml]
  · have hb0 : c.j0 * c.b0 ≤ N := by
      rcases le_total 0 c.b0 with h | h
      · linarith only [mul_le_mul_of_nonneg_right F.j0 h, F.b0]
      · linarith only [mul_nonpos_of_nonneg_of_nonpos t4 h, F.N0]
    rcases t10 with t | t | t
    · exact F.g1.trans t
    · rcases le_total 0 (c.b0 + r.qa) with h | h
      · linarith only [mul_le_mul_of_nonneg_right F.j0 h, t, F.hu, F.b0, hqj, F.hX]
      · linarith only [mul_nonpos_of_nonneg_of_nonpos t4 h, t, F.hu, F.N0, F.eJ0]
    · linarith only [t, hb0, F.hu, F.eJ0]

/-- First group, part 2: lower bound for the missing mass at `J`. -/
theorem geo2 {r : Row ℝ} {c : Box ℝ} {g : ℝ} {h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e : ℝ}
    (F : Facts r c h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e)
    (t12 : g + 1 / 2 ≤ c.h0 ∨ g + c.b1 ≤ c.h0 ∨ 0 < c.j0 ∧ g * c.j0 + r.u ≤ c.h0 * c.j0) : g * j ≤ DJ := by
  have f1 := F.h0; have f8 := F.j00
  rcases t12 with t | t | ⟨t, t'⟩
  · linarith only [mul_le_mul_of_nonneg_right (t.trans f1) f8, F.hDJ, F.hN]
  · linarith only [mul_le_mul_of_nonneg_right (t.trans f1) f8, F.hDJ, F.b1]
  · have hu : N ≤ r.u := by linarith only [F.hu, F.E0, F.eJ0]
    have h1 : r.u * c.j0 ≤ r.u * j := mul_le_mul_of_nonneg_left F.j0 (F.N0.trans hu)
    have h2 : N * c.j0 ≤ r.u * c.j0 := mul_le_mul_of_nonneg_right hu t.le
    have h3 : (g * c.j0 + r.u) * j ≤ (c.h0 * c.j0) * j := mul_le_mul_of_nonneg_right t' f8
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f1 f8) t.le
    have h5 : c.j0 * (g * j) ≤ c.j0 * DJ := by rw [F.hDJ]; linarith only [h1, h2, h3, h4]
    exact le_of_mul_le_mul_left h5 t

/-- First group, part 3: the deletions at `J`. -/
theorem geo3 {r : Row ℝ} {c : Box ℝ} {rho g DH eJ' ns : ℝ} {h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e : ℝ}
    (F : Facts r c h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e) (t3 : c.j1 < r.qa) (t11 : 0 < g) (hg : g * j ≤ DJ)
    (hDH : DS + DB ≤ DH) (t20 : 0 ≤ rho) (t21 : c.j1 ≤ 3 * ((eJ' - rho) * g)) (hpos : 0 ≤ eJ' - rho)
    (t22 : DH ≤ rho * (g * (r.qa - c.j1)) ∨ 1 / 2 - c.b0 ≤ rho * g ∨ rho ≤ 1 ∧ 1 / 2 - ns ≤ rho * (c.h0 - ns) ∧
      DH ≤ rho * ((r.qa - c.j1) * (c.h0 - (r.qa - c.j1))) ∧ DH ≤ rho * (ns * (c.h0 - ns))) :
    eJ + dJ ≤ eJ' * DJ := by
  have f8 := F.j00
  have hrho : dJ ≤ rho * DJ := by
    have hρg : rho * (g * j) ≤ rho * DJ := mul_le_mul_of_nonneg_left hg t20
    rcases t22 with t | t | ⟨r1, r2, r3, r4⟩
    · refine le_trans ?_ hρg
      have hqj1 : 0 < r.qa - c.j1 := sub_pos.mpr t3
      by_cases hd : dJ ≤ 0
      · exact hd.trans (mul_nonneg t20 (mul_nonneg t11.le f8))
      push Not at hd
      have h1 : (r.qa - c.j1) * dJ ≤ j * (DS + DB) :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith only [F.qa, F.j1]) hd.le) F.dJ1
      have h2 : j * (DS + DB) ≤ j * (rho * (g * (r.qa - c.j1))) := mul_le_mul_of_nonneg_left (hDH.trans t) f8
      have h3 : (r.qa - c.j1) * dJ ≤ (r.qa - c.j1) * (rho * (g * j)) := by linarith only [h1, h2]
      exact le_of_mul_le_mul_left h3 hqj1
    · refine le_trans ?_ hρg
      linarith only [F.dJ2, mul_le_mul_of_nonneg_right t f8, F.b0]
    · refine F.dJ3 rho fun n hn _ m hm1 hm2 => ?_
      exact rho_pt (n0 := r.qa - c.j1) (DH := DH) t20 r1 F.h0 (sub_pos.mpr t3) (by linarith only [hn, F.qa, F.j1]) r2 r3
        r4 (hm1.trans hDH) hm2
  have h1 := mul_le_mul_of_nonneg_left hg hpos
  have h2 := mul_le_mul_of_nonneg_right t21 f8
  linarith only [hrho, h1, h2, F.heJ, mul_le_mul_of_nonneg_right F.j1 f8]

theorem geo {K : Con ℝ} (hK : ConOK K) {r : Row ℝ} {c : Box ℝ} {p : Par ℝ}
    {h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e : ℝ}
    (F : Facts r c h j q N eJ DS DB DJ dJ dH RS RB RJ E E2 e) (T : (fm1 K r c p).holds) :
    GeoOK c p j DS DB DJ E E2 := by
  simp only [fm1, Fm.holds, hK.hf] at T
  push_cast at T
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t7', t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22⟩ := T
  have hh0 : 0 < c.h0 := by linarith only [t1]
  have hDJ0 : 0 ≤ DJ := by
    linarith only [mul_nonneg F.j00 (by linarith only [t1, F.h0] : (0:ℝ) ≤ h - 1 / 2), F.hDJ, F.hN]
  obtain ⟨hnl, hDb, hDH, hEb0⟩ := geo1 F t4 t5 t6 t7 t8 t9 t10 hDJ0
  have hg := geo2 F t12
  have hDJl : p.DJl ≤ DJ := by linarith only [mul_le_mul_of_nonneg_right F.j0 t11.le, t13, hg]
  have hDJh : DJ ≤ p.DJh := by
    rcases t14 with t | t
    · linarith only [mul_le_mul_of_nonneg_right F.j1 (sub_nonneg.mpr t7'), t, F.hDJ, hnl,
        mul_le_mul_of_nonneg_left F.h1 F.j00]
    · linarith only [t, hDb, F.DS0, F.DB0]
  have hsq := mul_self_le_mul_self hh0.le F.h0
  have hφ0 : 0 < p.phi := pos_of_mul_pos_left (by linarith only [t15] : 0 < p.phi * (c.h0 - 1 / 2)) (by linarith only [t1])
  have hψ0 : 0 < p.psi := pos_of_mul_pos_left (by linarith only [t16] : 0 < p.psi * (2 * (c.h0 * c.h0))) (by positivity)
  have hdH := F.dH1 p.phi p.psi (t15.trans (mul_le_mul_of_nonneg_left (by linarith only [F.h0]) hφ0.le))
    (t16.trans (mul_le_mul_of_nonneg_left (by linarith only [hsq]) hψ0.le))
  have hH := eps_H t17 hψ0.le F.DS0 F.DB0 hDH t18 t19
  have hpos : 0 ≤ p.eJ - p.rho := by
    have h0 : 0 * p.g ≤ (p.eJ - p.rho) * p.g := by linarith only [t21, F.j1, F.j00]
    exact le_of_mul_le_mul_right h0 t11
  have hJ := geo3 F t3 t11 hg hDH t20 t21 hpos t22
  have hDH0 : 0 ≤ p.DH := by linarith only [hDH, F.DS0, F.DB0]
  have hr : 0 ≤ 2 * p.phi - p.psi := sub_nonneg.mpr t17
  have s1 := mul_nonneg hDH0 (mul_nonneg hr (mul_self_nonneg p.l))
  have s2 : 0 ≤ p.DH * (2 * p.phi - (2 * p.phi - p.psi) * (2 * p.l - p.l * p.l)) :=
    mul_nonneg hDH0 (by linarith only [mul_nonneg hr (sq_nonneg (p.l - 1)), hψ0])
  exact ⟨hDH, hDb, hEb0, hg, t11, hDJl, hDJh, hDJ0, by linarith only [F.hE2, hdH, hH, hJ], t1, t2,
    by linarith only [t18, s1], by linarith only [t19, s2], by linarith only [hpos, t20]⟩

end DenseHalfK4Free.H0R.Cell
