module

public import BSharpCap.BSharpSound

/-!
# Theorem C for finite weighted K4-free graphs

`C = N(y)`, `Z` the rest, `h = 1 - d(y)`. For every real `la` some `u ∈ C` satisfies Lemma C (inequality `L` below). With `A = N(u) ∩ C`
the splits put weight `α` on `A`, `θ` on `C \ A`, `p` on `Z`. The paper uses the two one-parameter families `θ = 0` and `α = 1`; here all
`α, θ, p` of total mass `1/2` are allowed. Only Mantel is used.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace Cap

open WeightedK4Free

variable {k : ℕ}

/-- **Lemma C.** For every `la` some `u` in the support of `x` has
`vol(N(u)) ≥ am² + (a-am)² - la (a-am)`, with `a = |N(u)|`, `am = 2e/t` (multiplied by `t²`). -/
theorem lemmaC (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] {x : Fin k → ℝ} (hx : ∀ u, 0 ≤ x u) (ht : 0 < ∑ u, x u) (la : ℝ) :
    ∃ u, x u ≠ 0 ∧ ∀ am, am * (∑ u, x u) = 2 * ee G x →
      am ^ 2 + (nb G x u - am) ^ 2 - la * (nb G x u - am) ≤ cr G (loc G x u) x := by
  by_contra hno
  push Not at hno
  obtain ⟨am, ham⟩ : ∃ am, am * (∑ u, x u) = 2 * ee G x := ⟨2 * ee G x / ∑ u, x u, div_mul_cancel₀ _ ht.ne'⟩
  have h2e : ∑ v, x v * nb G x v = 2 * ee G x := by unfold ee; ring
  have hvol : ∑ u, x u * cr G (loc G x u) x = ∑ u, x u * nb G x u ^ 2 := by
    simp only [cr_loc]; rw [pair_comm]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hz : ∑ u, x u * (cr G (loc G x u) x - (am ^ 2 + (nb G x u - am) ^ 2 - la * (nb G x u - am))) = 0 := by
    have e1 : ∀ u, x u * (cr G (loc G x u) x - (am ^ 2 + (nb G x u - am) ^ 2 - la * (nb G x u - am)))
        = x u * cr G (loc G x u) x - x u * nb G x u ^ 2 + (2 * am + la) * (x u * nb G x u)
          - (2 * am + la) * am * x u := fun u => by ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hvol, h2e, ← ham]; ring
  have hneg : ∀ u, x u ≠ 0 → cr G (loc G x u) x - (am ^ 2 + (nb G x u - am) ^ 2 - la * (nb G x u - am)) < 0 := fun u hu => by
    obtain ⟨b, hb, h⟩ := hno u hu
    have : b = am := by rw [← ham] at hb; exact mul_right_cancel₀ ht.ne' hb
    rw [this] at h; linarith
  obtain ⟨u, hu⟩ : ∃ u, x u ≠ 0 := by
    by_contra h; push Not at h; simp [h] at ht
  have := Finset.sum_lt_sum (s := Finset.univ) (g := fun _ => (0 : ℝ))
    (f := fun u => x u * (cr G (loc G x u) x - (am ^ 2 + (nb G x u - am) ^ 2 - la * (nb G x u - am))))
    (fun u _ => by
      by_cases h : x u = 0
      · simp [h]
      · exact mul_nonpos_of_nonneg_of_nonpos (hx u) (hneg u h).le)
    ⟨u, Finset.mem_univ u, mul_neg_of_pos_of_neg (lt_of_le_of_ne (hx u) (Ne.symm hu)) (hneg u hu)⟩
  rw [hz, Finset.sum_const_zero] at this
  exact lt_irrefl _ this

/-- Side A for `μ` (mass on `A`), `θ`, `p`; `v = w/a` and `m = (missing A-Z mass)/a`. -/
noncomputable def sideA (h e E D a v m μ θ p : ℝ) : ℝ :=
  μ * θ * v + θ ^ 2 * (e - a * v) + p * ((1 / 2 - p * h) * h - (μ * m + θ * (D - a * m))) + p ^ 2 * E

/-- What Theorem C gives at a vertex of type `(d, e, E, D)`: numbers `a, v, m` for which every split fails. -/
structure TypeC (d e E D la a v m : ℝ) : Prop where
  a0 : 0 < a
  ad : a ≤ d
  v0 : 0 ≤ v
  we : a * v ≤ e
  vd : v ≤ d - a
  mt : e - a * v ≤ (d - a) ^ 2 / 4
  L : ∀ am, am * d = 2 * e → am ^ 2 + (a - am) ^ 2 - la * (a - am) ≤ a * v
  m0 : 0 ≤ m
  mh : m ≤ 1 - d
  y1 : a * m ≤ D
  y2 : D - a * m ≤ (d - a) * (1 - d)
  split : ∀ μ θ p, 0 ≤ μ → μ ≤ a → 0 ≤ θ → θ ≤ 1 → 0 ≤ p → p ≤ 1 → μ + θ * (d - a) + p * (1 - d) = 1 / 2 →
    425 / 6498 < sideA (1 - d) e E D a v m μ θ p ∨
    425 / 6498 < sideA (1 - d) e E D a v m (a - μ) (1 - θ) (1 - p)

/-- **Theorem C.** If no split of `W` has both sides `≤ c`, then for every `la > -2 am` the type of `y` admits `(a, v, m)` that satisfy
Lemma C, the Mantel bounds and the bounds on the missing mass, and for which all splits `(μ, θ, p)` fail. -/
theorem theoremC {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (y : Fin k)
    (he : 0 < ee W.G (W.nbh y)) {E D la : ℝ} (hE : W.density / 2 + ee W.G (W.nbh y) - W.S y ≤ E) (hD0 : 0 ≤ D)
    (hD : D ≤ W.deg y * (1 - W.deg y) - W.S y + 2 * ee W.G (W.nbh y))
    (hla : 0 < la * W.deg y + 4 * ee W.G (W.nbh y)) :
    ∃ a v m, TypeC (W.deg y) (ee W.G (W.nbh y)) E D la a v m := by
  have hx := W.nbh_nonneg y
  have hT : TriFreeOn W.G (W.nbh y) := W.triFree_nbhd y fun u hu => by
    by_contra h; exact hu (by simp [nbh, h])
  rw [← eZ_eq] at hE
  rw [← mis_nbh] at hD
  have hmass := W.nbh_mass y
  set d := W.deg y with hd
  set e := ee W.G (W.nbh y) with hedef
  have hd0 : 0 < d := by
    rcases (W.deg_nonneg y).eq_or_lt with h | h
    · exfalso
      have h1 := W.e_nbh_le y
      rw [← hd] at h1 h; rw [← h] at h1; linarith
    · exact h
  obtain ⟨u, hu, hL⟩ := lemmaC W.G hx (by rw [hmass]; exact hd0) la
  rw [hmass] at hL
  set A := loc W.G (W.nbh y) u with hAdef
  have hA0 : ∀ z, 0 ≤ A z := loc_nonneg W.G hx u
  let R : Fin k → ℝ := fun z => W.nbh y z - A z
  have hR0 : ∀ z, 0 ≤ R z := fun z => sub_nonneg.mpr (loc_le W.G hx u z)
  have eA : ee W.G A = 0 := ee_zero W.G fun a b ha hb hab => by
    obtain ⟨h1, h2⟩ := loc_adj W.G ha; obtain ⟨h3, h4⟩ := loc_adj W.G hb
    exact hT u a b hu h2 h4 h1 h3 hab
  let O : Fin k → ℝ := fun _ => 0
  have hN : W.nbh y = comb A R O 1 1 0 := by funext z; simp only [comb, R, O]; ring
  have zO : ∀ x : Fin k → ℝ, cr W.G x O = 0 := fun x => by simp [cr, nb, O]
  have eC := ee_comb W.G A R O 1 1 0
  rw [← hN, eA, ← hedef] at eC
  have hwv : cr W.G A (W.nbh y) = cr W.G A R := by
    rw [cr_comm, hN, cr_comb, ee_self, eA, cr_comm W.G R A]; ring
  rw [hwv] at hL
  have ma : ∑ z, A z = nb W.G (W.nbh y) u := loc_mass W.G (W.nbh y) u
  rw [← ma] at hL
  set a := ∑ z, A z with ha
  set w := cr W.G A R with hw
  have mR : ∑ z, R z = d - a := by simp only [R]; rw [Finset.sum_sub_distrib, hmass]
  have a0 : 0 ≤ a := Finset.sum_nonneg fun z _ => hA0 z
  have ad : a ≤ d := by have := Finset.sum_nonneg fun z (_ : z ∈ Finset.univ) => hR0 z; rw [mR] at this; linarith
  have w0 : 0 ≤ w := cr_nonneg W.G hA0 hR0
  have r0 := ee_nonneg W.G hR0
  have wa : w ≤ a * (d - a) := by
    rw [hw, ← mR, ha]; unfold cr; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (nb_le_mass W.G hR0 v) (hA0 v)
  have wm : ee W.G R ≤ (d - a) ^ 2 / 4 := by
    rw [← mR]; exact mantel_sub W y hR0 fun z => by have := hA0 z; simp only [R]; linarith
  have er : ee W.G R = e - w := by linarith
  -- `a > 0`
  obtain ⟨am, ham⟩ : ∃ am, am * d = 2 * e := ⟨2 * e / d, div_mul_cancel₀ _ hd0.ne'⟩
  have am0 : 0 < am := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hd0.le; linarith
  have apos : 0 < a := by
    rcases a0.eq_or_lt with h | h
    · exfalso
      have h1 := hL am ham
      rw [← h] at h1 wa
      have h2 : 0 < am * (2 * am + la) := by
        refine mul_pos am0 ?_
        have : 0 < (2 * am + la) * d := by linarith
        exact pos_of_mul_pos_left this hd0.le
      linarith
    · exact h
  set xA := mis W y A with hxA
  set xR := mis W y R with hxR
  have xA0 : 0 ≤ xA := mis_nonneg W y hA0
  have xR0 : 0 ≤ xR := mis_nonneg W y hR0
  have cr0 : ∀ {x : Fin k → ℝ}, (∀ u, 0 ≤ x u) → 0 ≤ cr W.G x (rst W y) := fun h => cr_nonneg W.G h (rst_nonneg W y)
  have xAh : xA ≤ a * (1 - d) := by have := cr0 hA0; rw [hxA]; unfold mis; rw [← ha, ← hd]; linarith
  have xRh : xR ≤ (d - a) * (1 - d) := by have := cr0 hR0; rw [hxR]; unfold mis; rw [mR, ← hd]; linarith
  have xs : mis W y (W.nbh y) = xA + xR := by rw [hN, mis_comb]; ring
  rw [xs] at hD
  -- the missing mass may be lowered to `D`
  set x' := min xA D with hx'
  have x'0 : 0 ≤ x' := le_min xA0 hD0
  have x'A : x' ≤ xA := min_le_left _ _
  have x'D : x' ≤ D := min_le_right _ _
  have x'R : D - x' ≤ xR := by
    rcases min_choice xA D with h | h <;> rw [hx', h] <;> linarith
  have hv : a * (w / a) = w := mul_div_cancel₀ w apos.ne'
  have hm : a * (x' / a) = x' := mul_div_cancel₀ x' apos.ne'
  have hE0 := eZ_nonneg W y
  refine ⟨a, w / a, x' / a, apos, ad, div_nonneg w0 a0, by rw [hv]; linarith, ?_, by rw [hv, ← er]; exact wm,
    fun b hb => by rw [hv]; exact hL b hb, div_nonneg x'0 a0, ?_, by rw [hm]; exact x'D, by rw [hm]; linarith, ?_⟩
  · rw [div_le_iff₀ apos]; linarith
  · rw [div_le_iff₀ apos]; linarith
  intro μ θ p μ0 μa θ0 θ1 p0 p1 hsum
  -- the split with weights `μ/a, θ, p`
  set α := μ / a with hα
  have hαa : α * a = μ := div_mul_cancel₀ μ apos.ne'
  have α0 : 0 ≤ α := div_nonneg μ0 a0
  have α1 : α ≤ 1 := (div_le_one apos).mpr μa
  have nn : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ z, 0 ≤ comb A R O s t 0 z := fun h1 h2 z =>
    add_nonneg (add_nonneg (mul_nonneg h1 (hA0 z)) (mul_nonneg h2 (hR0 z))) (by simp [O])
  have key := split hF y (S := comb A R O α θ 0) (S' := comb A R O (1 - α) (1 - θ) 0) (nn α0 θ0)
    (nn (sub_nonneg.mpr α1) (sub_nonneg.mpr θ1)) (fun z => by simp only [comb, R, O]; ring) p0 p1
    (by rw [sum_comb, mR, ← ha, hαa, ← hd]; linarith)
  -- one side, for `s = α` or `1 - α`
  have side : ∀ {s t q μ' : ℝ}, 0 ≤ s → 0 ≤ t → 0 ≤ q → s * a = μ' → μ' + t * (d - a) + q * (1 - d) = 1 / 2 →
      ee W.G (fun u => comb A R O s t 0 u + q * rst W y u) ≤ sideA (1 - d) e E D a (w / a) (x' / a) μ' t q := by
    intro s t q μ' s0 t0 q0 hs hsm
    rw [side_eq, mis_comb, sum_comb, ee_comb, eA, er, ← ha, mR, ← hd, hs, zO, zO, ← hxA, ← hxR]
    have h1 := mul_le_mul_of_nonneg_left hE (sq_nonneg q)
    have h2 := mul_nonneg (mul_nonneg q0 s0) (sub_nonneg.mpr x'A)
    have h3 := mul_nonneg (mul_nonneg q0 t0) (sub_nonneg.mpr x'R)
    have e1 : μ' * t * (w / a) = s * t * w := by rw [← hs]; field_simp
    have e2 : μ' * (x' / a) = s * x' := by rw [← hs]; field_simp
    unfold sideA
    rw [hv, hm, e1, e2, ← hw]
    have e3 : (1 : ℝ) / 2 - q * (1 - d) = μ' + t * (d - a) := by linarith
    rw [e3]; linarith
  rcases lt_max_iff.mp key with h | h
  · exact Or.inl (h.trans_le (side α0 θ0 p0 hαa hsum))
  · exact Or.inr (h.trans_le (side (sub_nonneg.mpr α1) (sub_nonneg.mpr θ1) (sub_nonneg.mpr p1)
      (by rw [sub_mul, hαa]; ring) (by linarith)))

end Cap
end DenseHalfK4Free
