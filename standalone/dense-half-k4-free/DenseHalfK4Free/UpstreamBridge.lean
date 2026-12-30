module

public import DenseHalfK4Free.Core
public import WeightedEquivalence
public import Mathlib.Topology.Order.Compact

/-!
# The bridge to the upstream statement

`k4_free_balanced_bipartition` (FormalConjectures/Arxiv/2611.07082/DenseHalfK4Free.lean) is equivalent to: no finite
weighted K4-free graph fails strictly at `c = 425/6498` with minimum degree `≥ 4c`. The weighted equivalence and the
rounding are the shelf theorems `k4_free_asymptotic_iff_weighted` and `fractional_bisection_round`. The minimum degree
comes from an actual maximizer over the simplex of weights, constructed below.
-/

@[expose] public section

namespace DenseHalfK4Free

open DHK4 Game7.Round3 Game7.Round4

/-- The shelf's sum over unordered edges is `ee`. -/
theorem edgeSum_eq_ee {k : ℕ} (G : SimpleGraph (Fin k)) [inst : DecidableRel G.Adj] (x : Fin k → ℝ) :
    edgeSum G x = ee G x := by
  classical
  obtain rfl : inst = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  let P := Finset.univ.filter fun p : Fin k × Fin k => G.Adj p.1 p.2
  let f := fun p : Fin k × Fin k => s(p.1, p.2)
  have hmap : ∀ p ∈ P, f p ∈ G.edgeFinset := fun p hp =>
    SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := G)).mpr (Finset.mem_filter.mp hp).2)
  have he : 2 * ee G x = ∑ p ∈ P, x p.1 * x p.2 := by
    unfold P ee nb
    rw [Finset.sum_filter, Fintype.sum_prod_type, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : G.Adj i j <;> simp [h]
  suffices h : 2 * ee G x = 2 * edgeSum G x by linarith
  rw [he, ← Finset.sum_fiberwise_of_maps_to hmap, edgeSum, Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) ?_
  intro e he'
  induction e using Sym2.inductionOn with
  | _ i j =>
    have hij := (SimpleGraph.mem_edgeSet (G := G)).mp (SimpleGraph.mem_edgeFinset.mp he')
    have hf : P.filter (fun p => f p = s(i, j)) = {(i, j), (j, i)} := by
      ext ⟨a, b⟩
      simp only [P, f, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · exact And.right
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hij, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hij.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hne : (i, j) ≠ (j, i) := fun h => hij.ne (congrArg Prod.fst h)
    rw [hf, Finset.sum_pair hne, Sym2.map_mk, Sym2.mul_mk]
    dsimp
    ring

/-! ### A continuous retraction onto balanced splits -/

noncomputable section Balance

variable {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]

/-- `al s * s ≤ 1/2`, with `al (1/2) = 1`. -/
def al (s : ℝ) : ℝ := 1 / (2 * max s (1 / 2))
def be (s : ℝ) : ℝ := (1 / 2 - al s * s) / (1 - al s * s)
/-- Scales `F` down if it is too heavy for `w`, then moves it towards `1` if it is too light. -/
def bal (w F : Fin k → ℝ) (v : Fin k) : ℝ :=
  al (∑ u, w u * F u) * F v + be (∑ u, w u * F u) * (1 - al (∑ u, w u * F u) * F v)

theorem max_pos_half (s : ℝ) : 0 < 2 * max s (1 / 2) := by
  have := le_max_right s (1 / 2); linarith
theorem al_mul_le (s : ℝ) : al s * s ≤ 1 / 2 := by
  unfold al
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (max_pos_half s)]
  linarith [le_max_left s (1 / 2)]
theorem al_pos (s : ℝ) : 0 < al s := div_pos one_pos (max_pos_half s)
theorem al_le_one (s : ℝ) : al s ≤ 1 := by
  unfold al; rw [div_le_one (max_pos_half s)]; linarith [le_max_right s (1 / 2)]
theorem be_nonneg (s : ℝ) : 0 ≤ be s :=
  div_nonneg (by linarith [al_mul_le s]) (by linarith [al_mul_le s])
theorem be_le_one (s : ℝ) : be s ≤ 1 := by
  unfold be; rw [div_le_one (by linarith [al_mul_le s])]; linarith

theorem continuous_al : Continuous al :=
  continuous_const.div (continuous_const.mul (continuous_id.max continuous_const)) fun s => (max_pos_half s).ne'
theorem continuous_be : Continuous be := by
  have h : Continuous fun s => al s * s := continuous_al.mul continuous_id
  exact (continuous_const.sub h).div (continuous_const.sub h) fun s => by
    have := al_mul_le s; exact ne_of_gt (by linarith)

theorem bal_mem {w F : Fin k → ℝ} (hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1) (v : Fin k) :
    0 ≤ bal w F v ∧ bal w F v ≤ 1 := by
  unfold bal
  set s := ∑ u, w u * F u
  have h1 : 0 ≤ al s * F v := mul_nonneg (al_pos s).le (hF v).1
  have h2 : al s * F v ≤ 1 := (mul_le_of_le_one_right (al_pos s).le (hF v).2).trans (al_le_one s)
  have h3 := mul_nonneg (be_nonneg s) (sub_nonneg.mpr h2)
  have h4 := mul_nonneg (sub_nonneg.mpr (be_le_one s)) (sub_nonneg.mpr h2)
  constructor <;> linarith

theorem bal_mass {w F : Fin k → ℝ} (hw : ∑ v, w v = 1) : ∑ v, w v * bal w F v = 1 / 2 := by
  unfold bal
  set s := ∑ u, w u * F u with hs
  have : ∀ v, w v * (al s * F v + be s * (1 - al s * F v))
      = al s * (1 - be s) * (w v * F v) + be s * w v := fun v => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hw, ← hs]
  have h : 0 < 1 - al s * s := by linarith [al_mul_le s]
  unfold be; field_simp; ring

theorem bal_eq {w F : Fin k → ℝ} (h : ∑ v, w v * F v = 1 / 2) : bal w F = F := by
  funext v
  have h1 : al (1 / 2) = 1 := by norm_num [al]
  have h2 : be (1 / 2) = 0 := by norm_num [be, h1]
  unfold bal; rw [h, h1, h2]; ring

theorem continuous_ee : Continuous (ee G) := by
  unfold ee nb
  refine continuous_const.mul (continuous_finsetSum _ fun v _ => (continuous_apply v).mul ?_)
  refine continuous_finsetSum _ fun u _ => ?_
  split_ifs
  exacts [continuous_apply u, continuous_const]

/-- Cost of the balanced split obtained from `F`. -/
def cost (w F : Fin k → ℝ) : ℝ :=
  max (ee G fun v => w v * bal w F v) (ee G fun v => w v * (1 - bal w F v))

theorem continuous_cost : Continuous (fun p : (Fin k → ℝ) × (Fin k → ℝ) => cost G p.1 p.2) := by
  have hw : ∀ v, Continuous fun p : (Fin k → ℝ) × (Fin k → ℝ) => p.1 v := fun v =>
    (continuous_apply v).comp continuous_fst
  have hF : ∀ v, Continuous fun p : (Fin k → ℝ) × (Fin k → ℝ) => p.2 v := fun v =>
    (continuous_apply v).comp continuous_snd
  have hs : Continuous fun p : (Fin k → ℝ) × (Fin k → ℝ) => ∑ u, p.1 u * p.2 u :=
    continuous_finsetSum _ fun u _ => (hw u).mul (hF u)
  have hb : ∀ v, Continuous fun p : (Fin k → ℝ) × (Fin k → ℝ) => bal p.1 p.2 v := fun v => by
    have h1 := (continuous_al.comp hs).mul (hF v)
    exact h1.add ((continuous_be.comp hs).mul (continuous_const.sub h1))
  exact ((continuous_ee G).comp (continuous_pi fun v => (hw v).mul (hb v))).max
    ((continuous_ee G).comp (continuous_pi fun v => (hw v).mul (continuous_const.sub (hb v))))

/-- **The maximizer.** Some weighting `w` attains the largest value `M` of the balanced split problem. -/
theorem exists_maximizer (hk : 0 < k) : ∃ (w : Fin k → ℝ) (M : ℝ),
    (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧
    (∀ F : Fin k → ℝ, (∀ v, 0 ≤ F v ∧ F v ≤ 1) → ∑ v, w v * F v = 1 / 2 →
      M ≤ max (ee G fun v => w v * F v) (ee G fun v => w v * (1 - F v))) ∧
    (∀ w' : Fin k → ℝ, (∀ v, 0 ≤ w' v) → ∑ v, w' v = 1 →
      ∃ F : Fin k → ℝ, (∀ v, 0 ≤ F v ∧ F v ≤ 1) ∧ ∑ v, w' v * F v = 1 / 2 ∧
        ee G (fun v => w' v * F v) ≤ M ∧ ee G (fun v => w' v * (1 - F v)) ≤ M) := by
  let K : Set (Fin k → ℝ) := Set.Icc 0 1
  have hK : IsCompact K := isCompact_Icc
  have hKn : K.Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hKm : ∀ F, F ∈ K ↔ ∀ v, 0 ≤ F v ∧ F v ≤ 1 := fun F =>
    ⟨fun h v => ⟨h.1 v, h.2 v⟩, fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩⟩
  have hval : Continuous fun w : Fin k → ℝ => sInf (cost G w '' K) :=
    hK.continuous_sInf (continuous_cost G)
  have hatt : ∀ w : Fin k → ℝ, ∃ F ∈ K, sInf (cost G w '' K) = cost G w F ∧ ∀ F' ∈ K, cost G w F ≤ cost G w F' :=
    fun w => hK.exists_sInf_image_eq_and_le hKn
      ((continuous_cost G).comp (continuous_const.prodMk continuous_id)).continuousOn
  let Δ : Set (Fin k → ℝ) := Set.Icc 0 1 ∩ {w | ∑ v, w v = 1}
  have hΔc : IsCompact Δ := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const)
  have hΔ : Δ.Nonempty := by
    refine ⟨Pi.single ⟨0, hk⟩ 1, ⟨fun v => ?_, fun v => ?_⟩, by simp⟩ <;>
      · simp only [Pi.single_apply, Pi.zero_apply, Pi.one_apply]; split_ifs <;> norm_num
  obtain ⟨w, hw, hmax⟩ := hΔc.exists_isMaxOn hΔ hval.continuousOn
  refine ⟨w, sInf (cost G w '' K), hw.1.1, hw.2, ?_, ?_⟩
  · intro F hF hm
    obtain ⟨F0, _, h0, hmin⟩ := hatt w
    rw [h0]
    have := hmin F ((hKm F).mpr hF)
    rwa [show cost G w F = max (ee G fun v => w v * F v) (ee G fun v => w v * (1 - F v)) by
      unfold cost; rw [bal_eq hm]] at this
  · intro w' h0 h1
    obtain ⟨F, hF, he, _⟩ := hatt w'
    have hle : sInf (cost G w' '' K) ≤ sInf (cost G w '' K) := hmax (show w' ∈ Δ from
      ⟨⟨h0, fun v => (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ v)).trans_eq h1⟩, h1⟩)
    rw [he] at hle
    exact ⟨bal w' F, bal_mem ((hKm F).mp hF), bal_mass h1, (le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- Adding mass `t` at `v` costs at most `t` times the degree of `v` in any larger profile. -/
theorem ee_add_vertex {w z : Fin k → ℝ} (hz1 : ∀ u, z u ≤ w u) (v : Fin k) {t : ℝ} (ht : 0 ≤ t) :
    ee G (fun u => z u + t * Pi.single (M := fun _ => ℝ) v 1 u) ≤ ee G z + t * nb G w v := by
  have h0 : ee G (Pi.single (M := fun _ => ℝ) v 1) = 0 := by
    unfold ee nb
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_eq_zero, mul_zero]
    intro u _
    by_cases h : u = v
    · subst h; simp
    · simp [h]
  have h1 : ∑ u, z u * nb G (fun u => t * Pi.single (M := fun _ => ℝ) v 1 u) u = t * nb G z v := by
    rw [pair_comm]; simp [Pi.single_apply]
  rw [ee_add G z (fun u => t * Pi.single (M := fun _ => ℝ) v 1 u), ee_smul, h0, h1]
  have := mul_le_mul_of_nonneg_left (nb_mono G hz1 v) ht
  linarith

end Balance

/-- If `M ≤ M (1-δ)² + (δ/2) d` for all small `δ > 0` then `d ≥ 4 M`, with no error term. -/
theorem compact_simplex_min_deg_step {M d wv : ℝ}
    (hwv : 0 < wv)
    (hmax : ∀ δ : ℝ, 0 < δ → δ < wv → M ≤ M * (1 - δ) ^ 2 + (δ / 2) * d) :
    4 * M ≤ d := by
  by_contra hlt
  push Not at hlt
  -- Choose `δ > 0` strictly smaller than `wv` and `(4 * M - d) / (2 * M)` (when `M > 0`),
  -- or simply pick `δ = min (wv / 2) ((4 * M - d) / (4 * (|M| + 1)))`.
  let gap : ℝ := 4 * M - d
  have hgap : 0 < gap := sub_pos.mpr hlt
  let δ : ℝ := min (wv / 2) (gap / (4 * (|M| + 1)))
  have hδ_pos : 0 < δ := by
    apply lt_min
    · linarith
    · positivity
  have hδ_lt : δ < wv := by
    calc δ ≤ wv / 2 := min_le_left _ _
      _ < wv := by linarith
  have hstep := hmax δ hδ_pos hδ_lt
  have hrew : (δ / 2) * (d - 4 * M + 2 * M * δ) ≥ 0 := by
    have h0 : M * (1 - δ) ^ 2 + (δ / 2) * d - M = (δ / 2) * (d - 4 * M + 2 * M * δ) := by ring
    linarith
  have hpos_half : 0 < δ / 2 := half_pos hδ_pos
  have hinner : 0 ≤ d - 4 * M + 2 * M * δ := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hpos_half hneg
    linarith
  have h2Mδ : 2 * M * δ ≤ gap / 2 := by
    have hMle : M ≤ |M| + 1 := by linarith [le_abs_self M]
    have hδle : δ ≤ gap / (4 * (|M| + 1)) := min_le_right _ _
    have hden : 0 < |M| + 1 := by linarith [abs_nonneg M]
    calc 2 * M * δ ≤ 2 * (|M| + 1) * δ := by
          exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
      _ ≤ 2 * (|M| + 1) * (gap / (4 * (|M| + 1))) := by
          exact mul_le_mul_of_nonneg_left hδle (by positivity)
      _ = gap / 2 := by
          field_simp [ne_of_gt hden]
          ring
  -- `d - 4M + 2Mδ = -gap + 2Mδ ≤ -gap/2 < 0`, contradiction!
  linarith

/-- **The maximizer inequality** (formerly the free hypothesis `hmax`): at a maximizer every vertex of positive
weight has degree at least `4 M`. -/
theorem maximizer_min_deg {k : ℕ} (W : WeightedK4Free k) {M : ℝ} (hF : W.FailsAt M)
    (hmax : ∀ w' : Fin k → ℝ, (∀ v, 0 ≤ w' v) → ∑ v, w' v = 1 →
      ∃ F : Fin k → ℝ, (∀ v, 0 ≤ F v ∧ F v ≤ 1) ∧ ∑ v, w' v * F v = 1 / 2 ∧
        ee W.G (fun v => w' v * F v) ≤ M ∧ ee W.G (fun v => w' v * (1 - F v)) ≤ M) :
    W.HasMinDeg (4 * M) := by
  intro v hv
  refine compact_simplex_min_deg_step hv fun δ hδ hδv => ?_
  have hv1 : W.w v ≤ 1 := by
    rw [← W.w_sum]; exact Finset.single_le_sum (fun i _ => W.w_nonneg i) (Finset.mem_univ v)
  have h1δ : 0 < 1 - δ := by linarith
  let e : Fin k → ℝ := Pi.single (M := fun _ => ℝ) v 1
  have hesum : ∑ u, e u = 1 := by simp [e]
  have he0 : ∀ u, 0 ≤ e u := fun u => by simp only [e, Pi.single_apply]; split_ifs <;> norm_num
  have hwe : ∀ u, 0 ≤ W.w u - δ * e u := fun u => by
    simp only [e, Pi.single_apply]
    split_ifs with h
    · subst h; linarith
    · simpa using W.w_nonneg u
  let w' : Fin k → ℝ := fun u => (W.w u - δ * e u) / (1 - δ)
  have hw' : ∀ u, (1 - δ) * w' u = W.w u - δ * e u := fun u => by simp only [w']; field_simp
  obtain ⟨F, hF01, hFm, hA, hB⟩ := hmax w' (fun u => div_nonneg (hwe u) h1δ.le) (by
    simp only [w', ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hesum, W.w_sum]
    field_simp)
  -- each side of the split of `w'`, scaled back, plus half of the removed mass
  let side : (Fin k → ℝ) → Fin k → ℝ := fun f u => (1 - δ) * (w' u * f u) + δ / 2 * e u
  have hbound : ∀ f : Fin k → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ 1) → ee W.G (fun u => w' u * f u) ≤ M →
      ee W.G (side f) ≤ M * (1 - δ) ^ 2 + δ / 2 * W.deg v := by
    intro f hf hle
    have h := ee_add_vertex W.G (w := W.w) (z := fun u => (1 - δ) * (w' u * f u)) (fun u => by
      rw [← mul_assoc, hw']
      have := mul_le_of_le_one_right (hwe u) (hf u).2
      have := mul_nonneg hδ.le (he0 u)
      linarith) v (half_pos hδ).le
    rw [ee_smul] at h
    have h2 := mul_le_mul_of_nonneg_left hle (sq_nonneg (1 - δ))
    rw [W.deg_eq]
    change ee W.G (fun u => (1 - δ) * (w' u * f u) + δ / 2 * e u) ≤ _
    linarith
  have hx0 : ∀ u, 0 ≤ side F u := fun u => by
    simp only [side]; rw [← mul_assoc, hw']
    exact add_nonneg (mul_nonneg (hwe u) (hF01 u).1) (mul_nonneg (half_pos hδ).le (he0 u))
  have hcompl : ∀ u, W.w u - side F u = side (fun u => 1 - F u) u := fun u => by
    simp only [side]; rw [← mul_assoc, ← mul_assoc, hw']; ring
  have hx1 : ∀ u, side F u ≤ W.w u := fun u => by
    have : 0 ≤ side (fun u => 1 - F u) u := by
      simp only [side]; rw [← mul_assoc, hw']
      exact add_nonneg (mul_nonneg (hwe u) (sub_nonneg.mpr (hF01 u).2)) (mul_nonneg (half_pos hδ).le (he0 u))
    linarith [hcompl u]
  have hxm : ∑ u, side F u = 1 / 2 := by
    simp only [side, Finset.sum_add_distrib, ← Finset.mul_sum, hFm, hesum]; ring
  have hfail := hF.profile hx0 hx1 hxm
  rw [show (fun u => W.w u - side F u) = side (fun u => 1 - F u) from funext hcompl] at hfail
  exact hfail.trans (max_le (hbound F hF01 hA)
    (hbound _ (fun u => ⟨sub_nonneg.mpr (hF01 u).2, sub_le_self _ (hF01 u).1⟩) hB))

/-- The one statement that remains to be proved: no strictly failing weighting of minimum degree `≥ 4c`. -/
def Exclusion : Prop :=
  ∀ (k : ℕ) (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) → W.HasMinDeg (dMin : ℝ) → False

/-- From the exclusion statement to the exact weighted bisection at `c`. -/
theorem weighted_of_exclusion (h : Exclusion) (k : ℕ) (H : SimpleGraph (Fin k)) (hH : H.CliqueFree 4)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ x : Fin k → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ 2 * (∑ i, x i) = (∑ i, w i) ∧
      edgeSum H x ≤ (425 / 6498 : ℝ) * (∑ i, w i) ^ 2 ∧
      edgeSum H (fun i => w i - x i) ≤ (425 / 6498 : ℝ) * (∑ i, w i) ^ 2 := by
  classical
  set T := ∑ i, w i with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => hw i
  rcases hT0.eq_or_lt with h0 | hTpos
  · have hz : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp h0.symm i (Finset.mem_univ i)
    refine ⟨fun _ => 0, fun i => ⟨le_rfl, hw i⟩, by rw [← h0]; simp, ?_, ?_⟩ <;>
      · rw [edgeSum_eq_ee, ← h0]; simp [ee, hz, nb]
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hT] at hTpos
    · exact hk
  obtain ⟨ws, M, hs0, hs1, hfail, hall⟩ := exists_maximizer H hk
  have hM : M ≤ (cExt : ℝ) := by
    by_contra hlt
    push Not at hlt
    let W : WeightedK4Free k := ⟨H, inferInstance, hH, ws, hs0, hs1⟩
    have hFA : W.FailsAt M := fun F hF => by
      rw [W.edgeMass_eq, W.edgeMass_eq]; exact hfail F hF.1 hF.2
    refine h k W ⟨M, hlt, hFA⟩ fun v hv => ?_
    have := maximizer_min_deg W hFA hall v hv
    have hd : (dMin : ℝ) = 4 * (cExt : ℝ) := by norm_num [dMin, cExt]
    rw [hd]; linarith
  obtain ⟨F, hF01, hFm, hA, hB⟩ := hall (fun i => w i / T) (fun i => div_nonneg (hw i) hTpos.le) (by
    rw [← Finset.sum_div]; exact div_self hTpos.ne')
  have hscale : ∀ f : Fin k → ℝ, (fun i => w i * f i) = fun i => T * (w i / T * f i) := fun f => by
    funext i; rw [← mul_assoc, mul_div_cancel₀ _ hTpos.ne']
  have hc : ((cExt : ℚ) : ℝ) = 425 / 6498 := by norm_num [cExt]
  have hfin : ∀ f : Fin k → ℝ, ee H (fun i => w i / T * f i) ≤ M →
      edgeSum H (fun i => w i * f i) ≤ 425 / 6498 * T ^ 2 := fun f hf => by
    rw [edgeSum_eq_ee, hscale, ee_smul, ← hc]
    have := mul_le_mul_of_nonneg_left (hf.trans hM) (sq_nonneg T)
    linarith
  refine ⟨fun i => w i * F i, fun i => ⟨mul_nonneg (hw i) (hF01 i).1, mul_le_of_le_one_right (hw i) (hF01 i).2⟩,
    ?_, hfin F hA, ?_⟩
  · have : ∑ i, w i * F i = T * ∑ i, w i / T * F i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, mul_div_cancel₀ _ hTpos.ne']
    rw [this, hFm]; ring
  · have : (fun i => w i - w i * F i) = fun i => w i * (1 - F i) := by funext i; ring
    rw [this]; exact hfin _ hB

/-- **Bridge.** The conclusion is verbatim the upstream `k4_free_balanced_bipartition`. -/
theorem k4_free_balanced_bipartition_of_exclusion (h : Exclusion) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 :=
  (k4_free_asymptotic_iff_weighted (425 / 6498)).mpr (weighted_of_exclusion h) ε hε

/-- The reduction loses nothing: the upstream statement implies `Exclusion`, so `Exclusion` is neither vacuous
nor stronger than the conjecture. -/
theorem exclusion_iff_upstream : Exclusion ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
  refine ⟨fun h ε hε => k4_free_balanced_bipartition_of_exclusion h ε hε, fun h k W hF _ => ?_⟩
  obtain ⟨M, hM, hFA⟩ := hF
  obtain ⟨x, hx, hm, hA, hB⟩ := (k4_free_asymptotic_iff_weighted (425 / 6498)).mp h k W.G W.k4Free W.w W.w_nonneg
  rw [W.w_sum] at hm hA hB
  rw [edgeSum_eq_ee] at hA hB
  have hc : ((cExt : ℚ) : ℝ) = 425 / 6498 := by norm_num [cExt]
  have := hFA.profile (fun v => (hx v).1) (fun v => (hx v).2) (by linarith)
  have := max_le hA hB
  rw [hc] at hM
  linarith

/-- Piece 0, `m ≤ 8c`: the constant split `1/2` already works. -/
theorem piece0_sparse {k : ℕ} (W : WeightedK4Free k) (hF : W.FailsStrict (cExt : ℝ))
    (hm : W.density ≤ (mSparse : ℝ)) : False := by
  obtain ⟨M, hM, hFA⟩ := hF
  have h := hFA.profile (x := fun v => 1 / 2 * W.w v) (fun v => mul_nonneg (by norm_num) (W.w_nonneg v))
    (fun v => by linarith [W.w_nonneg v]) (by rw [← Finset.mul_sum, W.w_sum]; norm_num)
  have e : (fun v => W.w v - 1 / 2 * W.w v) = fun v => 1 / 2 * W.w v := by funext v; ring
  rw [e, max_self, ee_smul] at h
  have hd := W.density_eq
  have hs : (mSparse : ℝ) = 8 * (cExt : ℝ) := by norm_num [mSparse, cExt]
  linarith

end DenseHalfK4Free
