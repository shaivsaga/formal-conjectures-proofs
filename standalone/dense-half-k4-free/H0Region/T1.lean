module

public import H0Region.Avg
public import H0Region.FlagRun

/-! # Lemma 3 on real weighted graphs, from the order-6 flag certificate -/

@[expose] public section

namespace DenseHalfK4Free
namespace H0R
open DenseHalfK4Free.H0R.Flag

section
variable {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]

/-- Index of the pair of a bit. -/
def hiLo : Fin 15 → Fin 6 × Fin 6 :=
  ![(1,0),(2,0),(2,1),(3,0),(3,1),(3,2),(4,0),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,3),(5,4)]

/-- Adjacency code of a 6-tuple. -/
def code (p : Fin 6 → Fin k) : ℕ := Nat.ofBits fun b : Fin 15 => decide (G.Adj (p (hiLo b).1) (p (hiLo b).2))

theorem code_lt (p : Fin 6 → Fin k) : code G p < 32768 := Nat.ofBits_lt_two_pow _

theorem pos_hiLo : ∀ i j : Fin 6, i ≠ j → ∃ b : Fin 15, b.val = pos i j ∧ (hiLo b = (i, j) ∨ hiLo b = (j, i)) := by
  decide

theorem bit_code (p : Fin 6 → Fin k) (i j : Fin 6) : bit (code G p) i j = decide (G.Adj (p i) (p j)) := by
  by_cases hij : i = j
  · subst hij; simp [bit]
  obtain ⟨b, hb, h⟩ := pos_hiLo i j hij
  have h1 : Nat.testBit (code G p) (pos i j) = decide (G.Adj (p (hiLo b).1) (p (hiLo b).2)) := by
    rw [← hb]; unfold code; rw [Nat.testBit_ofBits_lt _ _ b.2]
  have h2 : Nat.beq (i : ℕ) (j : ℕ) = false := by
    rw [Bool.eq_false_iff]; intro h3; exact hij (Fin.ext (Nat.eq_of_beq_eq_true h3))
  unfold bit; rw [h2, h1]
  rcases h with h | h <;> simp [h, G.adj_comm]

/-- Two codes below `2^15` with the same bits are equal. -/
theorem code_ext {c d : ℕ} (hc : c < 32768) (hd : d < 32768) (h : ∀ i j : Fin 6, bit c i j = bit d i j) : c = d := by
  refine Nat.eq_of_testBit_eq fun n => ?_
  by_cases hn : n < 15
  · have key : ∀ b : Fin 15, ∃ i j : Fin 6, Nat.beq (i : ℕ) j = false ∧ pos i j = b := by decide
    obtain ⟨i, j, h1, h2⟩ := key ⟨n, hn⟩
    have := h i j
    unfold bit at this; rw [h1, h2] at this; simpa using this
  · have hn' : 2 ^ 15 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hn)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc hn'), Nat.testBit_lt_two_pow (lt_of_lt_of_le hd hn')]

theorem code_eq_iff (p : Fin 6 → Fin k) {c : ℕ} (hc : c < 32768) :
    code G p = c ↔ ∀ i j : Fin 6, decide (G.Adj (p i) (p j)) = bit c i j :=
  ⟨fun h i j => by rw [← h, bit_code], fun h => code_ext (code_lt G p) hc fun i j => by rw [bit_code, h]⟩

/-- Weight of a tuple. -/
noncomputable def wt (x : Fin k → ℝ) (p : Fin 6 → Fin k) : ℝ := ∏ i, x (p i)
/-- Weighted number of tuples with code `c`. -/
noncomputable def PP (x : Fin k → ℝ) (c : ℕ) : ℝ := ∑ p, if code G p = c then wt x p else 0

theorem wt_nonneg {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (p : Fin 6 → Fin k) : 0 ≤ wt x p :=
  Finset.prod_nonneg fun _ _ => hx _
theorem PP_nonneg {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (c : ℕ) : 0 ≤ PP G x c :=
  Finset.sum_nonneg fun p _ => by split_ifs; exacts [wt_nonneg hx p, le_rfl]

theorem PP_tri {x : Fin k → ℝ} (hT : TriFreeOn G x) {c : ℕ} (hc : c < 32768) (h : tfree c = false) :
    PP G x c = 0 := by
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs with hp
  · by_contra hw
    have hx : ∀ i, x (p i) ≠ 0 := fun i hi => hw (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hb := (code_eq_iff G p hc).mp hp
    have key : ∀ a b d : Fin 6, (bit c a b && bit c a d && bit c b d) = false := by
      intro a b d
      rw [← hb a b, ← hb a d, ← hb b d, Bool.eq_false_iff]
      intro h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      exact hT _ _ _ (hx a) (hx b) (hx d) h3.1.1 h3.1.2 h3.2
    have : tfree c = true := by
      unfold tfree
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      exacts [key 0 1 2, key 0 1 3, key 0 1 4, key 0 1 5, key 0 2 3, key 0 2 4, key 0 2 5, key 0 3 4, key 0 3 5,
        key 0 4 5, key 1 2 3, key 1 2 4, key 1 2 5, key 1 3 4, key 1 3 5, key 1 4 5, key 2 3 4, key 2 3 5,
        key 2 4 5, key 3 4 5]
    rw [this] at h; exact absurd h (by decide)
  · rfl

theorem perm_inj (f : Fin 6 → Fin 6) (h : (1 <<< (f 0 : ℕ) ||| 1 <<< (f 1 : ℕ) ||| 1 <<< (f 2 : ℕ) ||| 1 <<< (f 3 : ℕ)
    ||| 1 <<< (f 4 : ℕ) ||| 1 <<< (f 5 : ℕ)) = 63) : Function.Surjective f := by
  intro m
  have h1 : ∀ m : Fin 6, Nat.testBit 63 m = true := by decide
  have h2 : ∀ a m : Fin 6, Nat.testBit (1 <<< (a : ℕ)) m = true → a = m := by decide
  have h3 := h1 m
  rw [← h] at h3
  simp only [Nat.testBit_or, Bool.or_eq_true] at h3
  rcases h3 with ((((h3 | h3) | h3) | h3) | h3) | h3
  exacts [⟨0, h2 _ _ h3⟩, ⟨1, h2 _ _ h3⟩, ⟨2, h2 _ _ h3⟩, ⟨3, h2 _ _ h3⟩, ⟨4, h2 _ _ h3⟩, ⟨5, h2 _ _ h3⟩]

/-- Relabelling does not change the weighted count. -/
theorem PP_iso (x : Fin k → ℝ) {r c w : ℕ} (hr : r < 32768) (hc : c < 32768) (hw : permOK w = true)
    (hi : isoOK r c w = true) : PP G x c = PP G x r := by
  unfold permOK at hw
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨⟨h0, h1, h2, h3, h4, h5⟩, hs⟩ := hw
  have blt : ∀ {n}, Nat.blt n 6 = true → n < 6 := fun h => Nat.le_of_ble_eq_true h
  let f : Fin 6 → Fin 6 := ![⟨dig w 0, blt h0⟩, ⟨dig w 1, blt h1⟩, ⟨dig w 2, blt h2⟩, ⟨dig w 3, blt h3⟩,
    ⟨dig w 4, blt h4⟩, ⟨dig w 5, blt h5⟩]
  have hf : ∀ i : Fin 6, (f i : ℕ) = dig w i := by intro i; fin_cases i <;> rfl
  have hsurj : Function.Surjective f := perm_inj f (Nat.eq_of_beq_eq_true hs)
  let π : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
  have hπ : ∀ i, π i = f i := fun i => rfl
  have hsym : ∀ (c i j : ℕ), bit c i j = bit c j i := by
    intro c i j; unfold bit pos
    by_cases hij : i = j
    · subst hij; rfl
    have e1 : Nat.beq i j = Nat.beq j i := by
      rw [Bool.eq_iff_iff]
      constructor <;> intro h <;> rw [Nat.eq_of_beq_eq_true h] <;> exact Nat.beq_refl _
    rw [e1]
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, Nat.lt_asymm h]
    · simp [h, Nat.lt_asymm h]
  have hbits : ∀ i j : Fin 6, bit r i j = bit c (f i) (f j) := by
    unfold isoOK pairs at hi
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨a01, a02, a03, a04, a05, a12, a13, a14, a15, a23, a24, a25, a34, a35, a45⟩ := hi
    have hlt : ∀ i j : Fin 6, i < j → bit r i j = bit c (dig w i) (dig w j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | assumption
    intro i j
    rw [hf, hf]
    rcases lt_trichotomy i j with h | h | h
    · exact hlt i j h
    · subst h; simp [bit]
    · rw [hsym r, hsym c]; exact hlt j i h
  let e : (Fin 6 → Fin k) ≃ (Fin 6 → Fin k) :=
    ⟨fun p i => p (π i), fun p i => p (π.symm i), fun p => by funext i; simp, fun p => by funext i; simp⟩
  refine Fintype.sum_equiv e _ _ fun p => ?_
  change _ = if code G (fun i => p (π i)) = r then wt x (fun i => p (π i)) else 0
  have hwt : wt x (fun i => p (π i)) = wt x p := Equiv.prod_comp π fun i => x (p i)
  have hiff : code G (fun i => p (π i)) = r ↔ code G p = c := by
    rw [code_eq_iff G _ hr, code_eq_iff G _ hc]
    constructor
    · intro h i j
      have := h (π.symm i) (π.symm j)
      rw [hbits, ← hπ, ← hπ] at this
      simpa using this
    · intro h i j
      rw [hbits, ← hπ, ← hπ]; exact h (π i) (π j)
  simp only [hiff, hwt]

/-- A sum over an interval of codes is a sum over the covering list. -/
theorem cover_sum (g : ℕ → ℝ) (hg : ∀ c, c < 32768 → tfree c = false → g c = 0) (hi : ℕ) (hhi : hi ≤ 32768) :
    ∀ (n : ℕ) (L : List (ℕ × ℕ × ℕ)), n ≤ hi → cover hi n L = true →
      ∑ c ∈ Finset.Ico (hi - n) hi, g c = (L.map fun e => g e.1).sum := by
  intro n
  induction n with
  | zero => intro L _ h; simp only [cover, List.isEmpty_iff] at h; subst h; simp
  | succ n ih =>
    intro L hn h
    have h1 : hi - (n + 1) < hi := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot h1, show hi - (n + 1) + 1 = hi - n by omega]
    unfold cover at h
    split_ifs at h with ht
    · cases L with
      | nil => simp at h
      | cons e L' =>
        simp only [Bool.and_eq_true] at h
        rw [ih L' (by omega) h.2, List.map_cons, List.sum_cons, Nat.eq_of_beq_eq_true h.1]
    · rw [ih L (by omega) h, hg _ (by omega) (by simpa using ht), zero_add]

theorem clsum_map (mats : List (ℕ × List (List ℤ))) (P : ℕ → ℝ) (R : ℕ) :
    ∀ L : List (ℕ × ℕ × ℕ), (∀ e ∈ L, e.2.1 < R) →
      (L.map fun e => P e.2.1 * (F mats e.1 : ℝ)).sum = ∑ r ∈ Finset.range R, P r * (clsum mats r L : ℝ) := by
  intro L
  induction L with
  | nil => intro _; simp [clsum]
  | cons e L ih =>
    intro h
    obtain ⟨c, r', w⟩ := e
    have hr : r' < R := h (c, r', w) (by simp)
    rw [List.map_cons, List.sum_cons, ih fun e he => h e (List.mem_cons_of_mem _ he)]
    have : ∀ r, P r * (clsum mats r ((c, r', w) :: L) : ℝ)
        = (if r' = r then P r * (F mats c : ℝ) else 0) + P r * (clsum mats r L : ℝ) := by
      intro r
      rw [show clsum mats r ((c, r', w) :: L)
        = if Nat.beq r' r then F mats c + clsum mats r L else clsum mats r L from rfl]
      by_cases hrr : r' = r
      · subst hrr; simp [mul_add]
      · have : Nat.beq r' r = false := by
          rw [Bool.eq_false_iff]; intro h3; exact hrr (Nat.eq_of_beq_eq_true h3)
        simp [this, hrr]
    simp only [this, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq]; simp [hr]

theorem sumsOK_get (mats : List (ℕ × List (List ℤ))) (L : List (ℕ × ℕ × ℕ)) :
    ∀ (S : List ℤ) (r0 : ℕ), sumsOK mats L r0 S = true → ∀ i, i < S.length → clsum mats (r0 + i) L = S.getD i 0 := by
  intro S
  induction S with
  | nil => intro _ _ i hi; simp at hi
  | cons s S ih =>
    intro r0 h i hi
    simp only [sumsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (r0 + 1) h.2 i (by simpa using hi)
      rw [show r0 + (i + 1) = r0 + 1 + i by omega, this]; simp

/-- One shard of the certificate. -/
theorem shard {x : Fin k → ℝ} (hT : TriFreeOn G x) {hi n : ℕ} {L : List (ℕ × ℕ × ℕ)} {S : List ℤ} (hhi : hi ≤ 32768)
    (hn : n ≤ hi) (h1 : L.all (entOK reps) = true) (h2 : cover hi n L = true) (h3 : sumsOK mats L 0 S = true)
    (hS : S.length = 38) :
    ∑ c ∈ Finset.Ico (hi - n) hi, PP G x c * (F mats c : ℝ)
      = ∑ r ∈ Finset.range 38, PP G x (reps.getD r 0) * (S.getD r 0 : ℝ) := by
  have hreps : ∀ r, r < 38 → reps.getD r 0 < 32768 := by decide
  rw [cover_sum (fun c => PP G x c * (F mats c : ℝ))
    (fun c hc ht => by simp only [PP_tri G hT hc ht, zero_mul]) hi hhi n L hn h2]
  -- codes in the list are below `2^15`
  have hcodes : ∀ (n : ℕ) (L : List (ℕ × ℕ × ℕ)), n ≤ hi → cover hi n L = true → ∀ e ∈ L, e.1 < 32768 := by
    intro n
    induction n with
    | zero => intro L _ h; simp only [cover, List.isEmpty_iff] at h; subst h; simp
    | succ n ih =>
      intro L hn h
      unfold cover at h
      split_ifs at h with ht
      · cases L with
        | nil => simp at h
        | cons e L' =>
          simp only [Bool.and_eq_true] at h
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | he'
          · rw [Nat.eq_of_beq_eq_true h.1]; omega
          · exact ih L' (by omega) h.2 e' he'
      · exact ih L (by omega) h
  have hent : ∀ e ∈ L, e.2.1 < 38 ∧ PP G x e.1 = PP G x (reps.getD e.2.1 0) := by
    intro e he
    have := List.all_eq_true.mp h1 e he
    obtain ⟨c, r, w⟩ := e
    simp only [entOK, Bool.and_eq_true] at this
    have hr : r < 38 := Nat.le_of_ble_eq_true this.1.1
    exact ⟨hr, PP_iso G x (hreps r hr) (hcodes n L hn h2 _ he) this.1.2 this.2⟩
  have e1 : (L.map fun e => PP G x e.1 * (F mats e.1 : ℝ)).sum
      = (L.map fun e => PP G x (reps.getD e.2.1 0) * (F mats e.1 : ℝ)).sum := by
    congr 1; exact List.map_congr_left fun e he => by rw [(hent e he).2]
  rw [e1, clsum_map mats (fun r => PP G x (reps.getD r 0)) 38 L fun e he => (hent e he).1]
  refine Finset.sum_congr rfl fun r hr => ?_
  have := sumsOK_get mats L S 0 h3 r (by rw [hS]; exact Finset.mem_range.mp hr)
  rw [zero_add] at this; rw [this]

/-- The certificate polynomial has nonnegative weighted sum on every weighted triangle-free graph. -/
theorem F_sum_nonneg {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (hT : TriFreeOn G x) :
    0 ≤ ∑ p : Fin 6 → Fin k, wt x p * (F mats (code G p) : ℝ) := by
  have e1 : ∑ p : Fin 6 → Fin k, wt x p * (F mats (code G p) : ℝ)
      = ∑ c ∈ Finset.Ico 0 32768, PP G x c * (F mats c : ℝ) := by
    unfold PP; simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp [code_lt G p]
  rw [e1]
  have s0 := shard G hT (hi := 2368) (n := 2368) (by norm_num) (by norm_num) ent_ok0 cover_ok0 sums_ok0 rfl
  have s1 := shard G hT (hi := 5477) (n := 3109) (by norm_num) (by norm_num) ent_ok1 cover_ok1 sums_ok1 rfl
  have s2 := shard G hT (hi := 9569) (n := 4092) (by norm_num) (by norm_num) ent_ok2 cover_ok2 sums_ok2 rfl
  have s3 := shard G hT (hi := 16467) (n := 6898) (by norm_num) (by norm_num) ent_ok3 cover_ok3 sums_ok3 rfl
  have s4 := shard G hT (hi := 20554) (n := 4087) (by norm_num) (by norm_num) ent_ok4 cover_ok4 sums_ok4 rfl
  have s5 := shard G hT (hi := 32768) (n := 12214) (by norm_num) (by norm_num) ent_ok5 cover_ok5 sums_ok5 rfl
  norm_num only at s0 s1 s2 s3 s4 s5
  rw [← Finset.sum_Ico_consecutive _ (by norm_num : 0 ≤ 20554) (by norm_num : 20554 ≤ 32768), ← Finset.sum_Ico_consecutive _ (by norm_num : 0 ≤ 16467) (by norm_num : 16467 ≤ 20554), ← Finset.sum_Ico_consecutive _ (by norm_num : 0 ≤ 9569) (by norm_num : 9569 ≤ 16467), ← Finset.sum_Ico_consecutive _ (by norm_num : 0 ≤ 5477) (by norm_num : 5477 ≤ 9569), ← Finset.sum_Ico_consecutive _ (by norm_num : 0 ≤ 2368) (by norm_num : 2368 ≤ 5477),
    s0, s1, s2, s3, s4, s5]
  have htot := List.all_eq_true.mp total_ok
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_nonneg fun r hr => mul_nonneg (PP_nonneg G hx _) ?_
  have := htot r (List.mem_range.mpr (Finset.mem_range.mp hr))
  simp only [decide_eq_true_eq] at this
  exact_mod_cast this

end
end H0R
end DenseHalfK4Free
