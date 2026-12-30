module

public import DHK4.Cover.Saving
public import DHK4.Cover.CoverPrice

/-! # Admissible saving coefficients, UPPER_PROOF section 4 -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free DHK4.Cover.Parts DHK4.Shoulder DHK4.Cover.Walk
open scoped BigOperators

/-! ## Scalar part -/

/-- `σ(B-σ) - max(m,σ)w` is concave in `σ`. -/
theorem conc_max {B m w p q x : ℝ} (hw : 0 ≤ w) (h1 : p ≤ x) (h2 : x ≤ q) :
    min (p * (B - p) - max m p * w) (q * (B - q) - max m q * w) ≤ x * (B - x) - max m x * w := by
  rcases (h1.trans h2).eq_or_lt with h | h
  · have : x = p := by linarith
    rw [this]; exact min_le_left _ _
  have hd : 0 < q - p := by linarith
  have a := sub_nonneg.mpr h1
  have b := sub_nonneg.mpr h2
  have hm : (q - p) * max m x ≤ (q - x) * max m p + (x - p) * max m q := by
    rcases le_total m x with g | g
    · rw [max_eq_right g]
      have g1 := mul_le_mul_of_nonneg_left (le_max_right m p) b
      have g2 := mul_le_mul_of_nonneg_left (le_max_right m q) a
      linarith
    · rw [max_eq_left g]
      have g1 := mul_le_mul_of_nonneg_left (le_max_left m p) b
      have g2 := mul_le_mul_of_nonneg_left (le_max_left m q) a
      linarith
  have hm' := mul_le_mul_of_nonneg_right hm hw
  have k1 := mul_le_mul_of_nonneg_left (min_le_left (p * (B - p) - max m p * w) (q * (B - q) - max m q * w)) b
  have k2 := mul_le_mul_of_nonneg_left (min_le_right (p * (B - p) - max m p * w) (q * (B - q) - max m q * w)) a
  have k3 := mul_nonneg hd.le (mul_nonneg a b)
  refine le_of_mul_le_mul_left ?_ hd
  linarith

/-- The value at `min σ (B/2)` is at least the value at any point below `σ` or at `σ` itself. -/
theorem half_val {B σ x : ℝ} (hx : x ≤ σ) : x * (B - x) ≤ min σ (B / 2) * (B - min σ (B / 2)) := by
  rcases le_total σ (B / 2) with h | h
  · rw [min_eq_left h]
    have := mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ B - σ - x)
    linarith
  · rw [min_eq_right h]
    linarith [sq_nonneg (x - B / 2)]

/-- `d(q - v/(s+d)) ≥ -[√v - √(sq)]₊²`. -/
theorem sqrt_tail {d q v s : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) (hv : 0 ≤ v) (hs : 0 < s) :
    -(max 0 (Real.sqrt v - Real.sqrt (s * q))) ^ 2 ≤ d * (q - v / (s + d)) := by
  have hT : 0 < s + d := by linarith
  have hsq : 0 ≤ s * q := mul_nonneg hs.le hq
  rcases le_total v (s * q) with h | h
  · rw [max_eq_left (sub_nonpos.mpr (Real.sqrt_le_sqrt h))]
    have : v / (s + d) ≤ q := by
      rw [div_le_iff₀ hT]; linarith [mul_nonneg hd hq]
    have := mul_nonneg hd (sub_nonneg.mpr this)
    linarith
  · rw [max_eq_right (sub_nonneg.mpr (Real.sqrt_le_sqrt h))]
    have a2 := Real.sq_sqrt hv
    have c2 := Real.sq_sqrt hsq
    set a := Real.sqrt v
    set c := Real.sqrt (s * q)
    have key : s * (s + d) * (d * (q - v / (s + d)) + (a - c) ^ 2) = ((s + d) * c - s * a) ^ 2 := by
      have e1 : (s + d) * (v / (s + d)) = v := mul_div_cancel₀ _ hT.ne'
      have e2 : s * (s + d) * (d * (q - v / (s + d)) + (a - c) ^ 2)
          = d * ((s + d) * (s * q) - s * ((s + d) * (v / (s + d)))) + s * (s + d) * (a - c) ^ 2 := by ring
      rw [e2, e1, ← a2, ← c2]; ring
    have h2 : 0 ≤ d * (q - v / (s + d)) + (a - c) ^ 2 :=
      nonneg_of_mul_nonneg_right (by rw [key]; exact sq_nonneg _) (mul_pos hs hT)
    linarith

/-! ## Local covers -/

variable {k : ℕ} (W : WeightedK4Free k)

/-- Covers of the edges inside the low neighbourhood of `v`. -/
def LocCover (v : Fin k) (S : Finset (Fin k)) : Prop :=
  (∀ u ∈ S, W.G.Adj v u ∧ W.deg u < 1 / 2) ∧
  ∀ x y, W.G.Adj x y → W.G.Adj v x → W.G.Adj v y → W.deg x < 1 / 2 → W.deg y < 1 / 2 → x ∈ S ∨ y ∈ S

theorem exists_min_cover (v : Fin k) : ∃ S, LocCover W v S ∧
    ∀ S', LocCover W v S' → coverWeight W S ≤ coverWeight W S' := by
  classical
  have hne : (Finset.univ.filter fun S => LocCover W v S).Nonempty :=
    ⟨Finset.univ.filter fun u => W.G.Adj v u ∧ W.deg u < 1 / 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun u hu => (Finset.mem_filter.mp hu).2,
      fun x _ _ hx _ hx' _ => Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hx'⟩)⟩⟩
  obtain ⟨S, hS, hm⟩ := Finset.exists_min_image _ (coverWeight W) hne
  exact ⟨S, (Finset.mem_filter.mp hS).2, fun S' h => hm S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

/-- Low part outside the neighbourhood. -/
noncomputable def Ov (v u : Fin k) : ℝ := lo W u - Jv W v u

theorem Ov_nn (v u : Fin k) : 0 ≤ Ov W v u := by
  have := lo_nn W u
  unfold Ov Jv loc; split_ifs <;> linarith
theorem Ov_mass (v : Fin k) : ∑ u, Ov W v u = W.lam - degL W v := by
  unfold Ov; rw [Finset.sum_sub_distrib, lo_sum, Jv_mass]

section
variable {W} {v : Fin k} {S : Finset (Fin k)} (hS : LocCover W v S)
include hS

theorem onS_le_Jv (u : Fin k) : onS W S u ≤ Jv W v u := by
  unfold onS
  split_ifs with h
  · unfold Jv loc; rw [ite_eq_left (hS.1 u h).1]
  · exact Jv_nn W v u

theorem loc_mass_S : ∑ u, onS W S u = coverWeight W S := by
  unfold onS coverWeight
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun u hu => ?_
  unfold lo; rw [ite_eq_left (hS.1 u hu).2]

theorem rest_indep : ee W.G (fun u => Jv W v u - onS W S u) = 0 := by
  refine ee_zero W.G fun a b ha hb hab => ?_
  have g : ∀ u, Jv W v u - onS W S u ≠ 0 → (W.G.Adj v u ∧ W.deg u < 1 / 2) ∧ u ∉ S := fun u hu => by
    have h1 : Jv W v u ≠ 0 := fun h => by
      have h2 := onS_le_Jv hS u; have h3 := onS_nn W S u
      rw [h] at h2 hu; exact hu (by linarith)
    have h4 := Jv_low W h1
    refine ⟨h4, fun hmem => hu ?_⟩
    unfold onS Jv loc; rw [ite_eq_left hmem, ite_eq_left h4.1, sub_self]
  rcases hS.2 a b hab (g a ha).1.1 (g b hb).1.1 (g a ha).1.2 (g b hb).1.2 with h | h
  exacts [(g a ha).2 h, (g b hb).2 h]

/-- Adding the rest of the low side turns a local cover into a low cover. -/
theorem cover_floor_local {z : ℝ} (hτ : TauGe W z) :
    z - (W.lam - degL W v) ≤ coverWeight W S := by
  classical
  let S' : Finset (Fin k) := Finset.univ.filter fun u => u ∈ S ∨ (W.deg u < 1 / 2 ∧ ¬ W.G.Adj v u)
  have h := hτ S' ⟨fun u hu => (Finset.mem_filter.mp hu).2.elim (fun h => (hS.1 u h).2) fun h => h.1,
    fun x y hxy hx hy => by
      by_cases ax : W.G.Adj v x
      · by_cases ay : W.G.Adj v y
        · rcases hS.2 x y hxy ax ay hx hy with h | h
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hy, ay⟩⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hx, ax⟩⟩)⟩
  have h2 : coverWeight W S' ≤ ∑ u, (onS W S u + Ov W v u) := by
    unfold coverWeight
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun u _ => ?_
    have g1 := onS_nn W S u; have g2 := Ov_nn W v u; have g3 := lo_nn W u
    split_ifs with hu
    · rcases hu with hu | ⟨hu, ha⟩
      · have : onS W S u = W.w u := by
          unfold onS lo; rw [ite_eq_left hu, ite_eq_left (hS.1 u hu).2]
        linarith
      · have : Ov W v u = W.w u := by
          unfold Ov Jv loc lo; rw [ite_eq_right ha, ite_eq_left hu, sub_zero]
        linarith
    · linarith
  rw [Finset.sum_add_distrib, loc_mass_S hS, Ov_mass] at h2
  linarith

/-- The enlarged cover `S + y(L - J)`: the edges of `J` are paid at the price of its mass. -/
theorem pay_local (hF : W.FailsStrict (cExt : ℝ)) (hl : 1 / 2 < W.lam) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    W.uMass - (1 - y) * (W.uMass - ee W.G (Jv W v)) ≤
      max (aVal W) (coverWeight W S + y * (W.lam - degL W v)) * WCoord W := by
  have hSJ := onS_le_Jv hS
  have hP : ∀ u, 0 ≤ onS W S u + y * Ov W v u ∧ onS W S u + y * Ov W v u ≤ lo W u := fun u => by
    have g1 := Ov_nn W v u
    refine ⟨add_nonneg (onS_nn W S u) (mul_nonneg y0 g1), ?_⟩
    have g2 := mul_le_of_le_one_left g1 y1
    have : lo W u = Jv W v u + Ov W v u := by unfold Ov; ring
    linarith [hSJ u]
  have h := (cover_price W (fun u => onS W S u + y * Ov W v u) hF hl
    (fun u => ⟨(hP u).1, (hP u).2.trans (by linarith [split W u, hi_nn W u])⟩)
    (fun u hu => by
      have e : lo W u = 0 := by unfold lo; exact ite_eq_right hu
      have := hP u; rw [e] at this; linarith)).2
  have hm : ∑ u, (onS W S u + y * Ov W v u) = coverWeight W S + y * (W.lam - degL W v) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, loc_mass_S hS, Ov_mass]
  rw [hm] at h
  have e : (fun u => if W.deg u < 1 / 2 then W.w u - (onS W S u + y * Ov W v u) else 0)
      = fun u => (Jv W v u - onS W S u) + (1 - y) * Ov W v u := by
    funext u
    have e1 : lo W u = Jv W v u + Ov W v u := by unfold Ov; ring
    split_ifs with hu
    · have : W.w u = lo W u := by unfold lo; rw [ite_eq_left hu]
      rw [this, e1]; ring
    · have e0 : lo W u = 0 := by unfold lo; exact ite_eq_right hu
      have g1 := Jv_nn W v u; have g2 := Ov_nn W v u; have g3 := onS_nn W S u; have g4 := hSJ u
      have g5 : Jv W v u = 0 := by linarith
      have g6 : Ov W v u = 0 := by linarith
      have g7 : onS W S u = 0 := by linarith
      rw [g5, g6, g7]; ring
  rw [e, ee_add' W.G, rest_indep hS, ee_smul, cr_smul_right] at h
  -- `u = e(J) + e(J, O) + e(O)`
  have hu : W.uMass = ee W.G (Jv W v) + ee W.G (Ov W v) + cr W.G (Jv W v) (Ov W v) := by
    rw [← lo_edges, ← ee_add' W.G]
    congr 1; funext u; unfold Ov; ring
  have h1 : cr W.G (fun u => Jv W v u - onS W S u) (Ov W v) ≤ cr W.G (Jv W v) (Ov W v) :=
    Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (by linarith [onS_nn W S u])
      (nb_nonneg W.G (Ov_nn W v) u)
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - y)
  have h3 : (1 - y) ^ 2 * ee W.G (Ov W v) ≤ (1 - y) * ee W.G (Ov W v) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (ee_nonneg W.G (Ov_nn W v))
  rw [hu] at h ⊢
  linarith

end

/-- A minimum cover also bounds the edges by the independent neighbourhoods inside `J`. -/
theorem edge_by_indep {v : Fin k} {σ : ℝ} (hσ : ∀ S', LocCover W v S' → σ ≤ coverWeight W S') :
    ee W.G (Jv W v) ≤ degL W v * (degL W v - σ) / 2 := by
  have h : ∀ u, Jv W v u * nb W.G (Jv W v) u ≤ Jv W v u * (degL W v - σ) := by
    intro u
    by_cases hu : Jv W v u = 0
    · simp [hu]
    refine mul_le_mul_of_nonneg_left ?_ (Jv_nn W v u)
    have hvu := (Jv_low W hu).1
    let S : Finset (Fin k) := Finset.univ.filter fun z => (W.G.Adj v z ∧ W.deg z < 1 / 2) ∧ ¬ W.G.Adj u z
    have h := hσ S ⟨fun z hz => (Finset.mem_filter.mp hz).2.1, fun a c hac ha hc ha' hc' => by
      by_contra hn
      push Not at hn
      have g1 : W.G.Adj u a := by
        by_contra h; exact hn.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ha, ha'⟩, h⟩)
      have g2 : W.G.Adj u c := by
        by_contra h; exact hn.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hc, hc'⟩, h⟩)
      exact W.no_k4 hvu ha hc g1 g2 hac⟩
    have e : coverWeight W S = degL W v - nb W.G (Jv W v) u := by
      unfold coverWeight
      rw [Finset.sum_filter, ← Jv_mass]
      unfold nb
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold Jv loc lo
      by_cases a1 : W.G.Adj v z <;> by_cases a2 : W.deg z < 1 / 2 <;> by_cases a3 : W.G.Adj u z <;>
        simp only [a1, a2, a3, ite_true, ite_false, and_true, and_false, not_true_eq_false,
          not_false_eq_true, and_self, sub_self, sub_zero]
    linarith
  have hs := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => h u
  rw [← Finset.sum_mul, Jv_mass] at hs
  unfold ee; linarith

theorem saving_coeff : SavingCoeffSpec := by
  intro k W B v R N K P f hF hI hv hs2 hWp hUR A n Bv ell L' hell hN hK hP hf0 hf1
  have eA : A = B.h1 - 1 / 2 := rfl
  have en : n = degH W v - (W.deg v - 1 / 2) := rfl
  have eB : Bv = degL W v := rfl
  have eell : ell = B.s - n := rfl
  have eL : L' = 1 / 2 - B.s := rfl
  clear_value L' ell n A
  have hl := hI.h_lo; have hh1 := hI.h_hi; have hlh := hI.h_half; have h11 := hI.h_lt_one
  have hl2 : 1 / 2 < W.lam := by linarith
  have ha : 0 < aVal W := sub_pos.mpr hl2
  have haA : aVal W ≤ A := by rw [eA]; unfold aVal; linarith
  have hA0 : 0 < A := lt_of_lt_of_le ha haA
  have hdeg := degH_add_degL W v
  have hBn : Bv = 1 / 2 - n := by rw [eB, en]; linarith
  have hBl : Bv ≤ W.lam := degL_le_lam W v
  obtain ⟨S, hS, hSm⟩ := exists_min_cover W v
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = coverWeight W S := ⟨_, rfl⟩
  rw [← hσ] at hSm
  have hσell : ell ≤ σ := by
    have h := cover_floor_local hS hI.tau_lo
    rw [← hσ, ← eB] at h
    unfold aVal at h; linarith
  have hσB : σ ≤ Bv := by
    rw [hσ, eB, ← loc_mass_S hS, ← Jv_mass]
    exact Finset.sum_le_sum fun u _ => onS_le_Jv hS u
  have hBL : Bv - ell = L' := by rw [hBn, eell, eL]; ring
  have hell2 : ell ≤ Bv / 2 := by unfold aVal at ha; linarith
  have hB0 : 0 ≤ Bv := by linarith
  -- the edges of `J`
  obtain ⟨e, he⟩ : ∃ e, e = ee W.G (Jv W v) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := he ▸ ee_nonneg W.G (Jv_nn W v)
  have heu : e ≤ W.uMass := by
    rw [he, ← lo_edges]
    have h := ee_add' W.G (Jv W v) (Ov W v)
    have e1 : (fun u => Jv W v u + Ov W v u) = lo W := funext fun u => by unfold Ov; ring
    rw [e1] at h
    linarith [ee_nonneg W.G (Ov_nn W v), cr_nonneg W.G (Jv_nn W v) (Ov_nn W v)]
  have heU : e ≤ B.U := heu.trans hI.u_hi
  have hes : e ≤ max (aVal W) σ * B.W_hi := by
    have h := pay_local hS hF hl2 le_rfl zero_le_one
    rw [← hσ, ← he] at h
    have h2 := mul_le_mul_of_nonneg_left hI.W_hi (ha.le.trans (le_max_left (aVal W) σ))
    have e1 : σ + 0 * (W.lam - degL W v) = σ := by ring
    rw [e1] at h
    linarith
  have hes' : e ≤ max A σ * B.W_hi :=
    hes.trans (mul_le_mul_of_nonneg_right (max_le_max haA le_rfl) hWp.le)
  -- the target
  suffices key : P ≤ min σ (Bv / 2) * (Bv - min σ (Bv / 2)) - e by
    have h := saving_base W v σ f hv hf0 hf1 fun S' h1 h2 => hSm S' ⟨h1, h2⟩
    dsimp only at h
    rw [Jv_eq, ← he, ← eB] at h
    exact (mul_le_mul_of_nonneg_left key (sq_nonneg f)).trans h
  have hself : σ * (Bv - σ) ≤ min σ (Bv / 2) * (Bv - min σ (Bv / 2)) := half_val le_rfl
  have hbase : ell * L' ≤ min σ (Bv / 2) * (Bv - min σ (Bv / 2)) := by
    rw [← hBL]; exact half_val hσell
  rcases hP with hP | ⟨hPN, hPK⟩
  · linarith
  -- `K` pays for large covers
  have hKbig : (K = R * (Bv - R - B.W_hi) ∧ R ≤ σ) ∨
      (2 * max A B.W_hi ≤ Bv ∧ K = Bv ^ 2 * (Bv - 2 * B.W_hi) / (4 * (Bv + 2 * B.W_hi)) ∧ Bv / 2 ≤ σ) →
      K ≤ min σ (Bv / 2) * (Bv - min σ (Bv / 2)) - e := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · have := half_val (B := Bv) h2
      rw [h1]; linarith
    · rw [min_eq_right h3, h2]
      have g1 := edge_by_indep W hSm
      rw [← he, ← eB] at g1
      have g2 : e ≤ σ * B.W_hi := by
        have : A ≤ σ := by linarith [le_max_left A B.W_hi]
        rwa [max_eq_right this] at hes'
      have hd : 0 < Bv + 2 * B.W_hi := by linarith [le_max_left A B.W_hi]
      have g3 : e ≤ Bv ^ 2 * B.W_hi / (Bv + 2 * B.W_hi) := by
        rw [le_div_iff₀ hd]
        linarith [mul_le_mul_of_nonneg_left g2 hB0, mul_le_mul_of_nonneg_left g1 hWp.le]
      have g4 : Bv ^ 2 * (Bv - 2 * B.W_hi) / (4 * (Bv + 2 * B.W_hi))
          = Bv / 2 * (Bv - Bv / 2) - Bv ^ 2 * B.W_hi / (Bv + 2 * B.W_hi) := by field_simp; ring
      rw [g4]; linarith
  -- the concave bound between `ell` and the breakpoint of `K`
  have hmid : ∀ m, 0 ≤ m → m ≤ A → e ≤ max m σ * B.W_hi →
      (N ≤ ell * L' - max m ell * B.W_hi) → (K = R * (Bv - R - B.W_hi) → m ≤ R) →
      P ≤ min σ (Bv / 2) * (Bv - min σ (Bv / 2)) - e := by
    intro m _ hmA hem hNm hKm
    rcases hK with hK | ⟨hK1, hK2⟩
    · rcases le_total R σ with h | h
      · exact hPK.trans (hKbig (Or.inl ⟨hK, h⟩))
      · have g := conc_max (B := Bv) (m := m) hWp.le hσell h
        rw [hBL, max_eq_right (hKm hK)] at g
        have : min N K ≤ min (ell * L' - max m ell * B.W_hi) (R * (Bv - R) - R * B.W_hi) :=
          min_le_min hNm (by rw [hK]; linarith)
        linarith [le_min hPN hPK]
    · rcases le_total (Bv / 2) σ with h | h
      · exact hPK.trans (hKbig (Or.inr ⟨hK1, hK2, h⟩))
      · have g := conc_max (B := Bv) (m := m) hWp.le hσell h
        have g1 : m ≤ Bv / 2 := by linarith [le_max_left A B.W_hi]
        rw [hBL, max_eq_right g1] at g
        have g2 : K ≤ Bv / 2 * (Bv - Bv / 2) - Bv / 2 * B.W_hi := by
          have hd : 0 < Bv + 2 * B.W_hi := by linarith
          have h5 : 0 ≤ Bv - 2 * B.W_hi := by linarith [le_max_right A B.W_hi]
          rw [hK2, div_le_iff₀ (by linarith)]
          linarith [mul_nonneg (mul_nonneg hB0 h5) hWp.le]
        have : min N K ≤ min (ell * L' - max m ell * B.W_hi) (Bv / 2 * (Bv - Bv / 2) - Bv / 2 * B.W_hi) :=
          min_le_min hNm g2
        linarith [le_min hPN hPK]
  rcases hN with hN | ⟨hs0, hsu, hAL, hN⟩
  · -- the first form of `N`
    by_cases hRA : K = R * (Bv - R - B.W_hi) ∧ R < A
    · have h1 : R * B.W_hi ≤ max A ell * B.W_hi :=
        mul_le_mul_of_nonneg_right (hRA.2.le.trans (le_max_left _ _)) hWp.le
      linarith
    · push Not at hRA
      exact hmid A hA0.le le_rfl hes' hN.le hRA
  · -- the second form of `N`
    rcases le_total (aVal W) σ with haσ | haσ
    · have hem : e ≤ max 0 σ * B.W_hi := by
        rw [max_eq_right (by linarith : 0 ≤ σ)]; rwa [max_eq_right haσ] at hes
      by_cases hR0 : K = R * (Bv - R - B.W_hi) ∧ R < 0
      · exact hPK.trans (hKbig (Or.inl ⟨hR0.1, by linarith [hR0.2]⟩))
      · push Not at hR0
        refine hmid 0 le_rfl hA0.le hem ?_ hR0
        rw [max_eq_right hell, hN]
        linarith [sq_nonneg (max 0 (Real.sqrt ((A + n) * B.W_hi) - Real.sqrt (B.s * (L' - A))))]
    · -- enlarge the cover to mass `a`
      obtain ⟨d, hd⟩ : ∃ d, d = σ - ell := ⟨_, rfl⟩
      have hd0 : 0 ≤ d := by linarith
      obtain ⟨T, hT⟩ : ∃ T, T = B.s + d := ⟨_, rfl⟩
      have hT0 : 0 < T := by linarith
      obtain ⟨M, hM⟩ : ∃ M, M = W.lam - degL W v := ⟨_, rfl⟩
      have hMa : M = aVal W + n := by rw [hM, ← eB, hBn]; unfold aVal; ring
      have hMT : M - (aVal W - σ) = T := by rw [hMa, hT, hd, eell]; ring
      have hM0 : 0 < M := by linarith
      obtain ⟨y, hy⟩ : ∃ y, y = (aVal W - σ) / M := ⟨_, rfl⟩
      have hyM : y * M = aVal W - σ := hy ▸ div_mul_cancel₀ _ hM0.ne'
      have hy0 : 0 ≤ y := hy ▸ div_nonneg (by linarith) hM0.le
      have hy1 : y ≤ 1 := hy ▸ (div_le_one hM0).mpr (by linarith)
      have h := pay_local hS hF hl2 hy0 hy1
      rw [← hσ, ← he, ← hM, hyM, show σ + (aVal W - σ) = aVal W by ring, max_self] at h
      -- `(1-y) e ≤ a W - y u ≤ (a - y (a+s)) W`
      have h1 := mul_le_mul_of_nonneg_left hsu hy0
      have h2 : M * (1 - y) = T := by rw [← hMT]; linarith
      have h3 : T * e ≤ (ell * T + M * d) * WCoord W := by
        have h4 : (1 - y) * e ≤ (aVal W - y * (aVal W + B.s)) * WCoord W := by linarith
        have h5 := mul_le_mul_of_nonneg_left h4 hM0.le
        have e1 : M * ((1 - y) * e) = T * e := by rw [← h2]; ring
        have e2 : M * ((aVal W - y * (aVal W + B.s)) * WCoord W)
            = (aVal W * M - (y * M) * (aVal W + B.s)) * WCoord W := by ring
        have e3 : aVal W * M - (aVal W - σ) * (aVal W + B.s) = ell * T + M * d := by
          rw [hMa, hT, hd, eell]; ring
        rw [e1, e2, hyM, e3] at h5
        exact h5
      have h6 : (ell * T + M * d) * WCoord W ≤ (ell * T + (A + n) * d) * B.W_hi := by
        have g1 : 0 ≤ ell * T + M * d := add_nonneg (mul_nonneg hell hT0.le) (mul_nonneg hM0.le hd0)
        have g2 := mul_le_mul_of_nonneg_left hI.W_hi g1
        have g3 := mul_le_mul_of_nonneg_right (by linarith : M ≤ A + n) hd0
        have g4 := mul_le_mul_of_nonneg_right g3 hWp.le
        linarith
      have h7 : e ≤ ell * B.W_hi + d * ((A + n) * B.W_hi / T) := by
        have : ell * B.W_hi + d * ((A + n) * B.W_hi / T) = (ell * T + (A + n) * d) * B.W_hi / T := by
          field_simp
        rw [this, le_div_iff₀ hT0]; linarith
      have h8 := sqrt_tail hd0 (by linarith : 0 ≤ L' - A)
        (mul_nonneg (by linarith : 0 ≤ A + n) hWp.le) hs0
      rw [← hT] at h8
      have h9 : σ * (Bv - σ) = ell * L' + d * (L' - σ) := by rw [← hBL, hd]; ring
      have h10 := mul_le_mul_of_nonneg_left (by linarith : L' - A ≤ L' - σ) hd0
      rw [hN] at hPN
      linarith

end DHK4.Cover
