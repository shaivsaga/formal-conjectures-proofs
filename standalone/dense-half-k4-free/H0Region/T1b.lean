module

public import H0Region.T1

/-! # Lemma 3: `⟨d, A d⟩ + I ≥ 8/125 t⁴ - (89/200)(2/5 t⁴ - 2 e t²)` for weighted triangle-free graphs -/

@[expose] public section

namespace DenseHalfK4Free
namespace H0R
open DenseHalfK4Free.H0R.Flag

section
variable {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]

theorem sum6 (f : Fin k → Fin k → Fin k → Fin k → Fin k → Fin k → ℝ) :
    ∑ p : Fin 6 → Fin k, f (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)
      = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g := by
  let E : (Fin 6 → Fin k) ≃ Fin k × Fin k × Fin k × Fin k × Fin k × Fin k :=
    ⟨fun p => (p 0, p 1, p 2, p 3, p 4, p 5), fun q => ![q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      fun p => by funext i; fin_cases i <;> rfl, fun q => rfl⟩
  refine (Fintype.sum_equiv E _ (fun q => f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2) fun p => rfl).trans ?_
  simp only [Fintype.sum_prod_type]

theorem testBit_code (p : Fin 6 → Fin k) (b : Fin 15) :
    Nat.testBit (code G p) b = decide (G.Adj (p (hiLo b).1) (p (hiLo b).2)) := by
  unfold code; rw [Nat.testBit_ofBits_lt _ _ b.2]

/-- Type of four labels. -/
def ty (a b c d : Fin k) : ℕ := code G ![a, b, c, d, a, a] % 64
/-- Flag of a fifth vertex. -/
def fl (a b c d e : Fin k) : ℕ := code G ![a, b, c, d, e, a] / 64 % 16

theorem ty_eq (p : Fin 6 → Fin k) : code G p % 64 = ty G (p 0) (p 1) (p 2) (p 3) := by
  unfold ty
  refine Nat.eq_of_testBit_eq fun n => ?_
  rw [show 64 = 2 ^ 6 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hn : n < 6
  · have key : ∀ b : Fin 6, Nat.testBit (code G p) b
        = Nat.testBit (code G ![p 0, p 1, p 2, p 3, p 0, p 0]) b := by
      intro b
      have h1 := testBit_code G p ⟨b, by omega⟩
      have h2 := testBit_code G ![p 0, p 1, p 2, p 3, p 0, p 0] ⟨b, by omega⟩
      simp only at h1 h2
      rw [h1, h2]; fin_cases b <;> rfl
    simp [hn, key ⟨n, hn⟩]
  · simp [hn]

theorem fl_eq (p : Fin 6 → Fin k) : code G p / 64 % 16 = fl G (p 0) (p 1) (p 2) (p 3) (p 4) := by
  unfold fl
  refine Nat.eq_of_testBit_eq fun n => ?_
  rw [show 64 = 2 ^ 6 by norm_num, show 16 = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hn : n < 4
  · have key : ∀ b : Fin 4, Nat.testBit (code G p) (b + 6)
        = Nat.testBit (code G ![p 0, p 1, p 2, p 3, p 4, p 0]) (b + 6) := by
      intro b
      have h1 := testBit_code G p ⟨b + 6, by omega⟩
      have h2 := testBit_code G ![p 0, p 1, p 2, p 3, p 4, p 0] ⟨b + 6, by omega⟩
      simp only at h1 h2
      rw [h1, h2]; fin_cases b <;> rfl
    simp [hn, key ⟨n, hn⟩]
  · simp [hn]

theorem fl_eq' (p : Fin 6 → Fin k) : code G p / 1024 % 16 = fl G (p 0) (p 1) (p 2) (p 3) (p 5) := by
  unfold fl
  refine Nat.eq_of_testBit_eq fun n => ?_
  rw [show 1024 = 2 ^ 10 by norm_num, show 64 = 2 ^ 6 by norm_num, show 16 = 2 ^ 4 by norm_num,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hn : n < 4
  · have key : ∀ b : Fin 4, Nat.testBit (code G p) (b + 10)
        = Nat.testBit (code G ![p 0, p 1, p 2, p 3, p 5, p 0]) (b + 6) := by
      intro b
      have h1 := testBit_code G p ⟨b + 10, by omega⟩
      have h2 := testBit_code G ![p 0, p 1, p 2, p 3, p 5, p 0] ⟨b + 6, by omega⟩
      simp only at h1 h2
      rw [h1, h2]; fin_cases b <;> rfl
    simp [hn, key ⟨n, hn⟩]
  · simp [hn]

theorem rowSum_nonneg (x : Fin k → ℝ) (φ : Fin k → ℕ) : ∀ rows : List (ℕ × List ℤ),
    0 ≤ ∑ e, ∑ g, x e * x g * (rowSum (φ e) (φ g) rows : ℝ) := by
  intro rows
  induction rows with
  | nil => simp [rowSum]
  | cons r rows ih =>
    obtain ⟨q, v⟩ := r
    have : ∑ e, ∑ g, x e * x g * (rowSum (φ e) (φ g) ((q, v) :: rows) : ℝ)
        = (q : ℝ) * (∑ e, x e * (v.getD (φ e) 0 : ℝ)) ^ 2 + ∑ e, ∑ g, x e * x g * (rowSum (φ e) (φ g) rows : ℝ) := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by simp only [rowSum]; push_cast; ring
    rw [this]; positivity

theorem look_none : ∀ (M : List (ℕ × List (List ℤ))) (s a b : ℕ), (M.any fun m => Nat.beq m.1 s) = false →
    look M s a b = 0 := by
  intro M
  induction M with
  | nil => intro _ _ _ _; rfl
  | cons m M ih =>
    intro s a b h
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    unfold look; rw [h.1]; simpa using ih s a b h.2

/-- Every type contributes a nonnegative quadratic form. -/
theorem look_nonneg (x : Fin k → ℝ) (φ : Fin k → ℕ) (hφ : ∀ e, φ e < 16) {s : ℕ} (hs : s < 64) :
    0 ≤ ∑ e, ∑ g, x e * x g * (look mats s (φ e) (φ g) : ℝ) := by
  have h := List.all_eq_true.mp sq_ok s (List.mem_range.mpr hs)
  by_cases hm : (mats.any fun m => Nat.beq m.1 s) = true
  · rw [ite_eq_left hm, Bool.and_eq_true] at h
    have hc : (0:ℝ) < ((lookSq sqs s).1 : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h.1
    have h2 : ∀ e g, ((lookSq sqs s).1 : ℝ) * (look mats s (φ e) (φ g) : ℝ)
        = (rowSum (φ e) (φ g) (lookSq sqs s).2 : ℝ) := by
      intro e g
      have h3 := List.all_eq_true.mp (List.all_eq_true.mp h.2 (φ e) (List.mem_range.mpr (hφ e))) (φ g)
        (List.mem_range.mpr (hφ g))
      exact_mod_cast (decide_eq_true_eq.mp h3)
    have h4 := rowSum_nonneg x φ (lookSq sqs s).2
    simp only [← h2] at h4
    have h5 : ∑ e, ∑ g, x e * x g * (((lookSq sqs s).1 : ℝ) * (look mats s (φ e) (φ g) : ℝ))
        = ((lookSq sqs s).1 : ℝ) * ∑ e, ∑ g, x e * x g * (look mats s (φ e) (φ g) : ℝ) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ => by ring
    rw [h5] at h4
    exact nonneg_of_mul_nonneg_right h4 hc
  · simp only [look_none mats s _ _ (Bool.eq_false_iff.mpr hm)]; simp

/-- Indicator of an edge. -/
noncomputable def ad (a b : Fin k) : ℝ := if G.Adj a b then 1 else 0

theorem nb_ad (y : Fin k → ℝ) (v : Fin k) : nb G y v = ∑ u, ad G v u * y u := by
  unfold nb ad; exact Finset.sum_congr rfl fun u _ => by split_ifs <;> simp

/-- Off-diagonal pair of edges `ab`, `cd` with no edge between them. -/
noncomputable def off (a b c d : Fin k) : ℝ :=
  if G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d then 1 else 0

theorem obj_real (a b c d : Fin k) :
    ((obj (decide (G.Adj a b)) (decide (G.Adj b c)) (decide (G.Adj c d)) (decide (G.Adj a c)) (decide (G.Adj a d))
      (decide (G.Adj b d)) : ℤ) : ℝ)
      = 228 - 890 * ad G a b + 2000 * (ad G a b * ad G b c * ad G c d) + 500 * off G a b c d := by
  unfold obj ad off
  by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj b c <;> by_cases h3 : G.Adj c d <;> by_cases h4 : G.Adj a c <;>
    by_cases h5 : G.Adj a d <;> by_cases h6 : G.Adj b d <;> simp [h1, h2, h3, h4, h5, h6] <;> norm_num

theorem off_le {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hT : TriFreeOn G x) :
    ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * x c * x d * off G a b c d ≤ 2 * I2 G x := by
  unfold I2
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases ha : x a = 0
  · simp [ha]
  by_cases hb : loc G x a b = 0
  · have hz : ∀ c d, x a * x b * x c * x d * off G a b c d = 0 := by
      intro c d
      unfold loc at hb; split_ifs at hb with h
      · simp [hb]
      · simp [off, h]
    simp [hz, hb]
  obtain ⟨hab, hxb⟩ := loc_adj G hb
  have hR := rest_nonneg G hx hT ha hxb hab
  have h1 : loc G x a b = x b := by simp [loc, hab]
  have h2 : 2 * (x a * (loc G x a b * ee G fun v => x v - loc G x a v - loc G x b v))
      = ∑ c, ∑ d, x a * x b * ((x c - loc G x a c - loc G x b c)
          * (if G.Adj c d then x d - loc G x a d - loc G x b d else 0)) := by
    rw [h1]; unfold ee nb; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [h2]
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
  by_cases ho : G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d
  · obtain ⟨_, hcd, h3, h4, h5, h6⟩ := ho
    apply le_of_eq; simp only [off, loc, hab, hcd, h3, h4, h5, h6]; simp; ring
  · have h7 : off G a b c d = 0 := by unfold off; rw [ite_eq_right ho]
    rw [h7, mul_zero]
    refine mul_nonneg (mul_nonneg (hx a) (hx b)) (mul_nonneg (hR c) ?_)
    split_ifs; exacts [hR d, le_rfl]

/-- **Lemma 3** (order-6 flag certificate). -/
theorem lemma3 {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hT : TriFreeOn G x) {t : ℝ} (ht : ∑ v, x v = t) :
    8 / 125 * t ^ 4 - 89 / 200 * (2 / 5 * t ^ 4 - 2 * ee G x * t ^ 2) ≤ P4 G x + I2 G x / 2 := by
  have ht0 : 0 ≤ t := ht ▸ Finset.sum_nonneg fun v _ => hx v
  have h2e : 2 * ee G x = ∑ a, ∑ b, x a * x b * ad G a b := by
    unfold ee; simp only [nb_ad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hP : P4 G x = ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * x c * x d * (ad G a b * ad G b c * ad G c d) := by
    unfold P4
    have e1 : ∀ u, x u * nb G x u * nb G (fun v => x v * nb G x v) u
        = ∑ a, ∑ c, ∑ d, x a * x u * x c * x d * (ad G a u * ad G u c * ad G c d) := by
      intro u
      have h0 : nb G (fun v => x v * nb G x v) u = ∑ c, ∑ d, ad G u c * (x c * (ad G c d * x d)) := by
        rw [nb_ad]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [nb_ad]; simp only [Finset.mul_sum]
      rw [h0, nb_ad, show x u * ∑ a, ad G u a * x a = ∑ a, x u * (ad G u a * x a) from Finset.mul_sum _ _ _,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have : ad G a u = ad G u a := by unfold ad; simp only [G.adj_comm]
      rw [this]; ring
    simp only [e1]; rw [Finset.sum_comm]
  have h0 := F_sum_nonneg G hx hT
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin k → Fin k → Fin k → Fin k → Fin k → Fin k → ℝ, ∀ a b c d e g, Φ a b c d e g
      = x a * x b * x c * x d * x e * x g *
          (200 * (228 - 890 * ad G a b + 2000 * (ad G a b * ad G b c * ad G c d) + 500 * off G a b c d)
            - (look mats (ty G a b c d) (fl G a b c d e) (fl G a b c d g) : ℝ)) :=
    ⟨_, fun _ _ _ _ _ _ => rfl⟩
  have hF : ∀ p : Fin 6 → Fin k, wt x p * (F mats (code G p) : ℝ) = Φ (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) := by
    intro p
    rw [hΦ]
    rw [← obj_real]
    unfold F
    rw [ty_eq, fl_eq, fl_eq']
    have b1 := bit_code G p 0 1; have b2 := bit_code G p 1 2; have b3 := bit_code G p 2 3
    have b4 := bit_code G p 0 2; have b5 := bit_code G p 0 3; have b6 := bit_code G p 1 3
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at b1 b2 b3 b4 b5 b6
    have v3 : ((3 : Fin 6) : ℕ) = 3 := rfl
    rw [v3] at b3 b5 b6
    rw [b1, b2, b3, b4, b5, b6]
    unfold wt; rw [Fin.prod_univ_six]; push_cast; ring
  rw [Finset.sum_congr rfl fun p _ => hF p, sum6 Φ] at h0
  simp only [hΦ] at h0
  -- split off the nonnegative forms
  have hsq : 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * x c * x d *
      ∑ e, ∑ g, x e * x g * (look mats (ty G a b c d) (fl G a b c d e) (fl G a b c d g) : ℝ) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      Finset.sum_nonneg fun d _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hx a) (hx b)) (hx c)) (hx d))
        (look_nonneg x _ (fun e => Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)))
  have hinner : ∀ a b c d, ∑ e, ∑ g, x a * x b * x c * x d * x e * x g *
        (200 * (228 - 890 * ad G a b + 2000 * (ad G a b * ad G b c * ad G c d) + 500 * off G a b c d)
          - (look mats (ty G a b c d) (fl G a b c d e) (fl G a b c d g) : ℝ))
      = 200 * t ^ 2 * (228 * (x a * x b * x c * x d) - 890 * (x a * x b * ad G a b * x c * x d)
          + 2000 * (x a * x b * x c * x d * (ad G a b * ad G b c * ad G c d))
          + 500 * (x a * x b * x c * x d * off G a b c d))
        - x a * x b * x c * x d *
          ∑ e, ∑ g, x e * x g * (look mats (ty G a b c d) (fl G a b c d e) (fl G a b c d g) : ℝ) := by
    intro a b c d
    have ht2 : t ^ 2 = ∑ e, ∑ g, x e * x g := by rw [← ht, sq, Finset.sum_mul_sum]
    rw [ht2]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ => by ring
  simp only [hinner] at h0
  have hsplit : ∑ a, ∑ b, ∑ c, ∑ d, (200 * t ^ 2 * (228 * (x a * x b * x c * x d) - 890 * (x a * x b * ad G a b * x c * x d)
          + 2000 * (x a * x b * x c * x d * (ad G a b * ad G b c * ad G c d))
          + 500 * (x a * x b * x c * x d * off G a b c d))
        - x a * x b * x c * x d *
          ∑ e, ∑ g, x e * x g * (look mats (ty G a b c d) (fl G a b c d e) (fl G a b c d g) : ℝ))
      = 200 * t ^ 2 * (228 * t ^ 4 - 890 * (2 * ee G x * t ^ 2) + 2000 * P4 G x
          + 500 * ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * x c * x d * off G a b c d)
        - ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * x c * x d *
          ∑ e, ∑ g, x e * x g * (look mats (ty G a b c d) (fl G a b c d e) (fl G a b c d g) : ℝ) := by
    have g1 : t ^ 4 = ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * x c * x d := by
      have : t ^ 4 = t * (t * (t * t)) := by ring
      rw [this]; nth_rw 4 [← ht]; nth_rw 3 [← ht]; nth_rw 2 [← ht]; nth_rw 1 [← ht]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => by ring
    have g2 : 2 * ee G x * t ^ 2 = ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * ad G a b * x c * x d := by
      rw [h2e, ← ht, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [g1, g2, hP]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [hsplit] at h0
  have hoff := off_le G hx hT
  rcases ht0.eq_or_lt with h | hpos
  · have hz : ∀ v, x v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hx v).mp (ht.trans h.symm) v (Finset.mem_univ v)
    have a1 : P4 G x = 0 := by unfold P4; simp [hz]
    have a2 : 0 ≤ I2 G x := I2_nonneg G hx hT
    rw [a1, ← h]; norm_num; linarith
  · have h3 : 0 ≤ 200 * t ^ 2 * (228 * t ^ 4 - 890 * (2 * ee G x * t ^ 2) + 2000 * P4 G x
          + 500 * ∑ a, ∑ b, ∑ c, ∑ d, x a * x b * x c * x d * off G a b c d) := by linarith
    have h4 := nonneg_of_mul_nonneg_right h3 (by positivity)
    linarith

end
end H0R
end DenseHalfK4Free
