module

public import BSharpCap.AffineSound
public import BSharpCap.TheoremCSound

/-!
# Soundness of the cap checker, Theorem B# part

`checkB` accepts a cap on a box of `(d, z)`. Then no weighted K4-free graph on which all splits fail has a vertex of that box with
`S` above the cap. The conditions of Theorem B# are monotone in `S`, so they are checked on the cap itself.
-/

@[expose] public section

set_option linter.unusedTactic false

namespace DenseHalfK4Free
namespace Cap

/-- What is known about the type `(d, z, S)` of a vertex of a failing graph. `E` and `D` are the edge mass outside and the missing mass
as computed from `S`. `s1`, `s2`: the two plain splits fail. -/
structure Pt (f : Fam) (d z S : ℝ) : Prop where
  d0 : 0 < d
  d1 : d < 1
  hi : f.hi = true → 1 / 2 ≤ d
  lo : f.hi = false → d ≤ 1 / 2
  E0 : 0 ≤ f.Es d z S
  D0 : 0 ≤ Ds d z S + f.dm
  s1 : f.hi = true → S < d * (2 * f.hm - 2 * (425 / 6498)) + d * z / 2
  s2 : f.hi = false → f.Es d z S ≤ 4 * (1 - d) ^ 2 * (425 / 6498) →
    (1 - d) ^ 2 * (425 / 6498) < (1 - d) ^ 2 * (d ^ 2 * z + (1 / 2 - d) * d) - (1 / 2 - d) * (1 - d) * Ds d z S
      + (1 / 2 - d) ^ 2 * f.Es d z S

/-- `CondA`, `CondB` get easier when `E` and `D` drop by the same amount and `κ` drops. -/
theorem CondA.mono {h E D κ κ' δ p θ : ℝ} (hδ : 0 ≤ δ) (hκ : κ ≤ κ') (w : Win h p) (h0 : 0 ≤ θ) (h1 : θ ≤ p)
    (hc : CondA h E D κ' p θ) : CondA h (E - δ) (D - δ) κ p θ := by
  obtain ⟨p0, p1, -, -⟩ := w
  have hq : 0 ≤ 1 - p := by linarith
  have ht : 0 ≤ 1 - θ := by linarith
  have e : tt h (E - δ) (D - δ) p = tt h E D p := by unfold tt; ring
  rcases hc with hc | hc | hc
  · refine Or.inl ?_
    have a1 := mul_nonneg hδ (mul_nonneg p0 (sub_nonneg.mpr h1))
    have a2 := mul_le_mul_of_nonneg_left hκ (mul_nonneg h0 ht)
    unfold uu at hc ⊢; linarith
  · refine Or.inr (Or.inl ?_)
    rw [e]; exact (mul_le_mul_of_nonneg_left hκ (mul_nonneg p0 ht)).trans hc
  · refine Or.inr (Or.inr ?_)
    rw [e]
    have := mul_le_mul_of_nonneg_left hκ (mul_nonneg ht (mul_nonneg hq h0)); linarith

theorem CondB.mono {h E D e l δ p : ℝ} (hδ : 0 ≤ δ) (hc : CondB h E D e l p) : CondB h (E - δ) (D - δ) e l p := by
  have e : tt h (E - δ) (D - δ) p = tt h E D p := by unfold tt; ring
  have m : ∀ q, uu h E q ≤ uu h (E - δ) q := fun q => by
    have := mul_nonneg (sq_nonneg q) hδ; unfold uu; linarith
  unfold CondB at hc ⊢
  rw [e]
  exact hc.imp (fun h => h.trans (m p)) (Or.imp id (Or.imp (fun h => h.trans (m _)) id))

/-- The statement proved by a tree. -/
def Goal (f : Fam) (md : Bool) (d z S κ p q : ℝ) : Prop :=
  if md then (q ≤ p → CondA (1 - d) (f.Es d z S) (Ds d z S) κ p q)
  else CondB (1 - d) (f.Es d z S) (Ds d z S) (d ^ 2 * z) 0 p

theorem enc_q {ε : Fin 6 → ℝ} {p : ℝ} {ap : AF} (hp : Enc ε ap (2097152 * p)) :
    Enc ε ((AF.k T).sub ap) (2097152 * (1 - p)) := by
  refine Enc.of_eq (by
    repeat' (first
      | assumption
      | (with_reducible apply Enc.mul)
      | (with_reducible apply Enc.add)
      | (with_reducible apply Enc.sub)
      | (with_reducible apply Enc.sm)
      | (with_reducible apply Enc.k))) ?_
  rw [T_val]; ring

section Leaf

variable {f : Fam} (hf : f.Ok) {ε : Fin 6 → ℝ} (hε : Cube ε) {d z S s p q κ : ℝ} {ad az as ap aq : AF}
  (hd : Enc ε ad (2097152 * d)) (hz : Enc ε az (2097152 * z)) (hs : Enc ε as (2097152 * s)) (hp : Enc ε ap (2097152 * p))
include hf hε hd hz hp

include hs in
theorem enc_U5 : Enc ε (U5 f ad az as ap) (16 * f.n * 2097152 ^ 5 * uu (1 - d) (f.Es d z (f.cap d (d ^ 2 * z) + s)) p) := by
  have h := enc_E3 hf hε hd hz hs
  have h' := enc_h1 hd
  unfold U5
  refine Enc.of_eq (by
    repeat' (first
      | assumption
      | (with_reducible apply Enc.mul)
      | (with_reducible apply Enc.add)
      | (with_reducible apply Enc.sub)
      | (with_reducible apply Enc.sm)
      | (with_reducible apply Enc.k))) ?_
  push_cast [T_val, T3_val, T5_val]; rw [hf.cc]; unfold uu; ring

theorem enc_C5 (S : ℝ) : Enc ε (C5 f ad az ap) (16 * f.n * 2097152 ^ 5 * tt (1 - d) (f.Es d z S) (Ds d z S) p) := by
  have h := enc_e3 hε hd hz
  unfold C5
  refine Enc.of_eq (by
    repeat' (first
      | assumption
      | (with_reducible apply Enc.mul)
      | (with_reducible apply Enc.add)
      | (with_reducible apply Enc.sub)
      | (with_reducible apply Enc.sm)
      | (with_reducible apply Enc.k))) ?_
  push_cast [T_val, T3_val, T5_val]; rw [hf.cc, hmN hf]; unfold tt Fam.Es Ds; ring

end Leaf

theorem leaf_sound {f : Fam} (hf : f.Ok) {ε : Fin 6 → ℝ} (hε : Cube ε) {d z S s p q κ : ℝ} {ad az as ap aq : AF}
    (hd : Enc ε ad (2097152 * d)) (hz : Enc ε az (2097152 * z)) (hs : Enc ε as (2097152 * s)) (hp : Enc ε ap (2097152 * p))
    (hq : Enc ε aq (2097152 * q)) (P : Pt f d z S) (hS : f.cap d (d ^ 2 * z) + s ≤ S) (hκ : ∀ w, κ ≤ d ^ 2 * kz w z)
    (w : Win (1 - d) p) (q0 : 0 ≤ q) {md : Bool} {x : Kd} (h : leaf f md ad az ap aq as x = true) :
    Goal f md d z S κ p q := by
  have n0 := hf.n0
  have hE := enc_E3 hf hε hd hz hs
  have hD := enc_D3 hf hε hd hz hs
  have hq1 := enc_q hp
  have hp1 := enc_q hq
  have hU := enc_U5 hf hε hd hz hs hp
  have hUq := enc_U5 hf hε hd hz hs hq1
  have hM := enc_m2 hε hd hp
  have hMq := enc_m2 hε hd hq1
  set S0 := f.cap d (d ^ 2 * z) + s with hS0
  have hC := enc_C5 hf hε hd hz hp S0
  -- passing from `S0` to `S`
  have eE : f.Es d z S = f.Es d z S0 - (S - S0) := by unfold Fam.Es; ring
  have eD : Ds d z S = Ds d z S0 - (S - S0) := by unfold Ds; ring
  have hδ : 0 ≤ S - S0 := by linarith
  have goalA : ∀ w', md = true → (q ≤ p → CondA (1 - d) (f.Es d z S0) (Ds d z S0) (d ^ 2 * kz w' z) p q) →
      Goal f md d z S κ p q := fun w' hm hc => by
    unfold Goal; rw [hm, ite_eq_left rfl, eE, eD]
    exact fun hqp => (hc hqp).mono hδ (hκ w') w q0 hqp
  have goalB : md = false → CondB (1 - d) (f.Es d z S0) (Ds d z S0) (d ^ 2 * z) 0 p → Goal f md d z S κ p q := fun hm hc => by
    unfold Goal; rw [hm, ite_eq_right (by simp), eE, eD]
    exact hc.mono hδ
  have sc : ∀ {x : ℝ} (m : ℕ), 0 ≤ 16 * f.n * 2097152 ^ m * x → 0 ≤ x := fun m h =>
    nonneg_of_mul_nonneg_right h (by positivity)
  have scn : ∀ {x : ℝ} (m : ℕ), 16 * f.n * 2097152 ^ m * x < 0 → x < 0 := fun {x} m h => by
    by_contra hx
    push Not at hx
    exact absurd h (not_lt.mpr (mul_nonneg (by positivity) hx))
  have m4 : mt (1 - d) p = (2 * 2097152 ^ 2 * (1 / 2 - (1 - p) * (1 - d))) * (2 * 2097152 ^ 2 * (1 / 2 - (1 - p) * (1 - d)))
      / (16 * 2097152 ^ 4) := by unfold mt; ring
  cases x with
  | out =>
    simp only [leaf, Bool.and_eq_true] at h
    refine goalA false h.1 fun hqp => ?_
    have := Enc.neg hε (hp.sub hq) h.2; linarith
  | wa => exact absurd (Enc.neg hε hM h) (by have := w.2.2.1; push Not; positivity)
  | wb => exact absurd (Enc.neg hε hMq h) (by have := w.2.2.2; push Not; positivity)
  | dn =>
    exfalso
    have h1 := Enc.neg hε (hD.add (Enc.k _)) h
    push_cast [T3_val] at h1
    have e : (f.dM : ℝ) = 16 * f.n * f.dm := by unfold Fam.dm; field_simp
    rw [e] at h1
    have h2 := scn (x := Ds d z S0 + f.dm) 3 (by linarith)
    have := P.D0; linarith
  | en =>
    exfalso
    have h1 := scn 3 (Enc.neg hε hE h)
    have := P.E0; linarith
  | s1 =>
    exfalso
    simp only [leaf, Bool.and_eq_true] at h
    have h3 := enc_S3 hf hε hd hz hs
    have h1 := Enc.pos hε ((h3.sub (hd.sm _)).sub ((hd.mul hε hz).sm _)) h.2
    push_cast [T_val, T2_val] at h1
    rw [hf.cc, hmN hf] at h1
    have h2 := sc (x := S0 - d * (2 * f.hm - 2 * (425 / 6498)) - d * z / 2) 3 (by linarith)
    have := P.s1 h.1; linarith
  | f w' =>
    simp only [leaf, Bool.and_eq_true] at h
    refine goalA w' h.1 fun _ => Or.inl ?_
    have hK := enc_K5 hε hd hz w'
    have h1 := Enc.pos hε (((hp1.mul hε hU).add (hq.mul hε (hUq.add ((hq1.mul hε hD).sm _)))).sm _ |>.sub
      (((hq.mul hε hp1).mul hε hK).sm _)) h.2
    push_cast [T_val] at h1
    exact sc 7 (by linarith)
  | r w' =>
    simp only [leaf, Bool.and_eq_true] at h
    refine goalA w' h.1 fun _ => Or.inr (Or.inl ?_)
    have hK := enc_K5 hε hd hz w'
    have h1 := Enc.pos hε ((hC.sm _).sub (((hp.mul hε hp1).mul hε hK).sm _)) h.2
    push_cast [T2_val] at h1
    have := sc (x := tt (1 - d) (f.Es d z S0) (Ds d z S0) p - p * (1 - q) * (d ^ 2 * kz w' z)) 7 (by linarith)
    linarith
  | m w' =>
    simp only [leaf, Bool.and_eq_true] at h
    refine goalA w' h.1 fun _ => Or.inr (Or.inr ?_)
    have hK := enc_K5 hε hd hz w'
    have h1 := Enc.pos hε ((((hp1.mul hε hC).sm _).sub (((hp1.mul hε (hq1.mul hε hq)).mul hε hK).sm _)).sub
      (((hp.sub hq).mul hε (hMq.mul hε hMq)).sm _)) h.2
    push_cast [T2_val, T3_val] at h1
    have := sc (x := (1 - q) * tt (1 - d) (f.Es d z S0) (Ds d z S0) p
      - ((1 - q) * ((1 - p) * q * (d ^ 2 * kz w' z)) + (p - q) * mt (1 - d) p)) 8 (by rw [m4]; linarith)
    linarith
  | u =>
    simp only [leaf, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact goalB h.1 (Or.inl (sc 5 (Enc.pos hε hU h.2)))
  | g =>
    simp only [leaf, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine goalB h.1 (Or.inr (Or.inl ?_))
    have h1 := Enc.pos hε (hC.sub ((hp.mul hε (hMq.mul hε hMq)).sm _)) h.2
    have := sc (x := tt (1 - d) (f.Es d z S0) (Ds d z S0) p - p * mt (1 - d) p) 5 (by rw [m4]; linarith)
    linarith
  | w =>
    simp only [leaf, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine goalB h.1 (Or.inr (Or.inr (Or.inl ?_)))
    have h1 := Enc.pos hε (hUq.sub ((hMq.mul hε hMq).sm _)) h.2
    push_cast [T_val] at h1
    have := sc (x := uu (1 - d) (f.Es d z S0) (1 - p) - mt (1 - d) p) 5 (by rw [m4]; linarith)
    linarith
  | t =>
    simp only [leaf, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine goalB h.1 (Or.inr (Or.inr (Or.inr ?_)))
    have he := enc_e3 hε hd hz
    have h1 := Enc.pos hε (hC.sub ((hp.mul hε he).sm _)) h.2
    push_cast [T_val] at h1
    have := sc (x := tt (1 - d) (f.Es d z S0) (Ds d z S0) p - p * (d ^ 2 * z)) 5 (by linarith)
    linarith

/-- An accepted `s2` node raises the cap. -/
theorem s2_sound {f : Fam} (hf : f.Ok) {ε : Fin 6 → ℝ} (hε : Cube ε) {d z S : ℝ} {ad az : AF}
    (hd : Enc ε ad (2097152 * d)) (hz : Enc ε az (2097152 * z)) (P : Pt f d z S) (hS : f.cap d (d ^ 2 * z) ≤ S) {s : Nat}
    (h : s2ok f ad az s = true) : f.cap d (d ^ 2 * z) + s / 1048576 ≤ S := by
  have n0 := hf.n0
  unfold s2ok at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hh, h1⟩, h2⟩ := h
  have hl := P.lo hh
  have kE : ∀ m : ℕ, Enc ε (AF.k (2 * (m : Int))) (2097152 * ((m : ℝ) / 1048576)) := fun m =>
    (Enc.k _).of_eq (by push_cast; ring)
  have k0 : Enc ε (AF.k 0) (2097152 * (0 : ℝ)) := (Enc.k _).of_eq (by norm_num)
  have hh1 := enc_h1 hd
  have e0 := enc_E3 hf hε hd hz k0
  have e1 := enc_E3 hf hε hd hz (kE s)
  have d1 := enc_D3 hf hε hd hz (kE s)
  have he := enc_e3 hε hd hz
  have q1 := Enc.pos hε (((hh1.mul hε hh1).sm _).sub e0) h1
  have hv : Enc ε ((AF.k T).sub (AF.sm 2 ad)) (2 * 2097152 * (1 / 2 - d)) :=
    ((Enc.k _).sub (hd.sm _)).of_eq (by push_cast [T_val]; ring)
  have q2 := Enc.pos hε (((((hh1.mul hε hh1).mul hε (((Enc.k _).sub (he.sm _)).sub ((hv.mul hε hd).sm _))).sm _).add
    (((hv.mul hε hh1).mul hε d1).sm _)).sub ((hv.mul hε hv).mul hε e1)) h2
  push_cast [T_val, T3_val] at q1 q2
  rw [hf.cc] at q1 q2
  set S1 := f.cap d (d ^ 2 * z) + (s : ℝ) / 1048576 with hS1
  have r1 : 0 ≤ 16 * f.n * 2097152 ^ 3 * (4 * (1 - d) ^ 2 * (425 / 6498) - f.Es d z (f.cap d (d ^ 2 * z) + 0)) := by linarith
  have r1' := nonneg_of_mul_nonneg_right r1 (by positivity)
  have r2 : 0 ≤ 16 * f.n * (4 * 2097152 ^ 5) * ((1 - d) ^ 2 * (425 / 6498) - (1 - d) ^ 2 * (d ^ 2 * z + (1 / 2 - d) * d)
      + (1 / 2 - d) * (1 - d) * Ds d z S1 - (1 / 2 - d) ^ 2 * f.Es d z S1) := by linarith
  have r2' := nonneg_of_mul_nonneg_right r2 (by positivity)
  by_contra hlt
  push Not at hlt
  have hs := P.s2 hh (by unfold Fam.Es at r1' ⊢; linarith)
  have hv0 : 0 ≤ (1 / 2 - d) * (S1 - S) := mul_nonneg (by linarith) (by linarith)
  unfold Fam.Es Ds at hs r2'
  linarith

theorem chk_sound {f : Fam} (hf : f.Ok) {md : Bool} {d z S p q κ : ℝ} (P : Pt f d z S) (hκ : ∀ w, κ ≤ d ^ 2 * kz w z)
    (w : Win (1 - d) p) (q0 : 0 ≤ q) (hc : f.cap d (d ^ 2 * z) ≤ S) :
    ∀ (t : Tr) {dl dh zl zh pl ph ql qh : Int} {s : Nat}, chk f md t dl dh zl zh pl ph ql qh s = true →
      In1 dl dh d → In1 zl zh z → In1 pl ph p → In1 ql qh q → f.cap d (d ^ 2 * z) + s / 1048576 ≤ S →
      Goal f md d z S κ p q
  | .lf x, dl, dh, zl, zh, pl, ph, ql, qh, s, h, i1, i2, i3, i4, hS => by
    have i0 : In1 0 0 0 := by constructor <;> norm_num
    obtain ⟨ε, hε, e0, e1, e2, e3, -, -⟩ := box_eps i1 i2 i3 i4 i0 i0
    exact leaf_sound (s := (s : ℝ) / 1048576) hf hε e0 e1 ((Enc.k _).of_eq (by push_cast; ring)) e2 e3 P hS hκ w q0 h
  | .nd l r, dl, dh, zl, zh, pl, ph, ql, qh, s, h, i1, i2, i3, i4, hS => by
    rw [chk, Bool.and_eq_true] at h
    exact i1.half.elim (fun i => chk_sound hf P hκ w q0 hc l h.1 i i2 i3 i4 hS)
      fun i => chk_sound hf P hκ w q0 hc r h.2 i i2 i3 i4 hS
  | .nz l r, dl, dh, zl, zh, pl, ph, ql, qh, s, h, i1, i2, i3, i4, hS => by
    rw [chk, Bool.and_eq_true] at h
    exact i2.half.elim (fun i => chk_sound hf P hκ w q0 hc l h.1 i1 i i3 i4 hS)
      fun i => chk_sound hf P hκ w q0 hc r h.2 i1 i i3 i4 hS
  | .np l r, dl, dh, zl, zh, pl, ph, ql, qh, s, h, i1, i2, i3, i4, hS => by
    rw [chk, Bool.and_eq_true] at h
    exact i3.half.elim (fun i => chk_sound hf P hκ w q0 hc l h.1 i1 i2 i i4 hS)
      fun i => chk_sound hf P hκ w q0 hc r h.2 i1 i2 i i4 hS
  | .nq l r, dl, dh, zl, zh, pl, ph, ql, qh, s, h, i1, i2, i3, i4, hS => by
    rw [chk, Bool.and_eq_true] at h
    exact i4.half.elim (fun i => chk_sound hf P hκ w q0 hc l h.1 i1 i2 i3 i hS)
      fun i => chk_sound hf P hκ w q0 hc r h.2 i1 i2 i3 i hS
  | .s2 s' t, dl, dh, zl, zh, pl, ph, ql, qh, s, h, i1, i2, i3, i4, hS => by
    rw [chk, Bool.and_eq_true] at h
    have i0 : In1 0 0 0 := by constructor <;> norm_num
    obtain ⟨ε, hε, e0, e1, -, -, -, -⟩ := box_eps i1 i2 i0 i0 i0 i0
    exact chk_sound hf P hκ w q0 hc t h.2 i1 i2 i3 i4 (s2_sound hf hε e0 e1 P hc h.1)

/-- An accepted box satisfies all conditions of Theorem B#. -/
theorem checkB_closed {f : Fam} {dl dh zl zh : Int} {a b : Tr} (h : checkB f dl dh zl zh a b = true) {d z S κ : ℝ}
    (P : Pt f d z S) (hκ : ∀ w, κ ≤ d ^ 2 * kz w z) (hd : In1 dl dh d) (hz : In1 zl zh z) (hS : f.cap d (d ^ 2 * z) ≤ S) :
    Closed (1 - d) (f.Es d z S) (Ds d z S) (d ^ 2 * z) κ 0 := by
  unfold checkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h0, hA⟩, hB⟩ := h
  have hf := Fam.ok_sound h0
  have i01 : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → In1 0 1048576 x := fun h0 h1 => ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hS' : f.cap d (d ^ 2 * z) + ((0 : ℕ) : ℝ) / 1048576 ≤ S := by simpa using hS
  refine ⟨fun p θ w h0 h1 => ?_, fun p w => ?_⟩
  · have := chk_sound hf P hκ w h0 hS a hA hd hz (i01 w.1 w.2.1) (i01 h0 (h1.trans w.2.1)) hS'
    unfold Goal at this; rw [ite_eq_left rfl] at this; exact this h1
  · have := chk_sound hf P hκ w le_rfl hS b hB hd hz (i01 w.1 w.2.1) (i01 le_rfl zero_le_one) hS'
    unfold Goal at this; rw [ite_eq_right (by simp)] at this; exact this

end Cap
end DenseHalfK4Free
