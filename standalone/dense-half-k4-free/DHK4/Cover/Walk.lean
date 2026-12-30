module

public import DHK4.Cover.WalkCross
public import DHK4.Cover.WalkDelete
public import DHK4.Cover.WalkRetained
public import DHK4.Cover.WalkIdentities

/-! # `walk_refutes`: assembly of the deletion, the walk and the averaging (25) -/

@[expose] public section

namespace DHK4.Cover
open DenseHalfK4Free
open scoped BigOperators
namespace Walk

theorem conc {a m M κ h : ℝ} (h1 : a ≤ M) (h2 : M ≤ m) :
    min ((a - κ) * (h - a)) ((m - κ) * (h - m)) ≤ (M - κ) * (h - M) := by
  rcases le_total (M + a) (h + κ) with h3 | h3
  · refine (min_le_left _ _).trans ?_
    linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3)]
  · refine (min_le_right _ _).trans ?_
    linarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ M + m - (h + κ))]

theorem final_num {l t w wl A Ah ε E μ mu η z0 F N : ℝ} (hl : l < 1) (ht0 : 0 < t) (ht : t ≤ 1 - l)
    (hw : wl ≤ w) (hA : A ≤ Ah) (hε : ε ≤ E) (hμ0 : 0 ≤ μ) (hμ : μ ≤ mu) (hmu : mu < 1 / 2)
    (hB1 : 0 ≤ μ * (1 - μ) / 4 - A + η) (hz : 0 < z0)
    (hT : (1 - l) ^ 2 ≤ 16 * (wl - Ah))
    (hN : N = ε / 2 - F + A + μ ^ 2 / 4 + RR (μ * (1 - μ) / 4 - A + η) z0)
    (hav : 8 * (w - A) ^ 2 ≤ t ^ 2 * (N + (w - A)))
    (htest : wl + E / 2 - F + mu ^ 2 / 4 + RR (max 0 (mu * (1 - mu) / 4 - Ah + η)) z0
      < 8 * (wl - Ah) ^ 2 / (1 - l) ^ 2) : False := by
  have hl' : 0 < 1 - l := by linarith
  have hTT : 0 < (1 - l) ^ 2 := by positivity
  have hNe : 0 ≤ N + (w - A) := by
    by_contra hn; push Not at hn
    have := mul_neg_of_pos_of_neg (by positivity : 0 < t ^ 2) hn
    linarith [sq_nonneg (w - A)]
  have h1 : 8 * (w - A) ^ 2 ≤ (1 - l) ^ 2 * (N + (w - A)) :=
    hav.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le ht 2) hNe)
  have h2 : 8 * (wl - Ah) ^ 2 ≤ (1 - l) ^ 2 * (N + (wl - Ah)) := by
    linarith [mul_nonneg (by linarith : 0 ≤ (w - A) - (wl - Ah))
      (by linarith : 0 ≤ 8 * ((w - A) + (wl - Ah)) - (1 - l) ^ 2)]
  rw [lt_div_iff₀ hTT] at htest
  have h3 := lt_of_lt_of_le htest h2
  rw [mul_comm] at h3
  have h4 := lt_of_mul_lt_mul_left h3 hTT.le
  have hmm : μ * (1 - μ) ≤ mu * (1 - mu) := by
    linarith [mul_nonneg (sub_nonneg.mpr hμ) (by linarith : 0 ≤ 1 - μ - mu)]
  have hsq : μ ^ 2 ≤ mu ^ 2 := pow_le_pow_left₀ hμ0 hμ 2
  have hB2 : mu * (1 - mu) / 4 - Ah + η ≤ max 0 (mu * (1 - mu) / 4 - Ah + η) := le_max_right _ _
  have hB20 : 0 ≤ max 0 (mu * (1 - mu) / 4 - Ah + η) := le_max_left _ _
  have hR : RR (μ * (1 - μ) / 4 - A + η) z0 + A ≤ RR (max 0 (mu * (1 - mu) / 4 - Ah + η)) z0 + Ah := by
    rcases le_total (μ * (1 - μ) / 4 - A + η) (max 0 (mu * (1 - mu) / 4 - Ah + η)) with h | h
    · linarith [(RR_mono hB1 h hz).1]
    · linarith [(RR_mono hB20 h hz).2]
  rw [hN] at h4
  linarith

variable {k : ℕ} (W : WeightedK4Free k)

theorem Ms_eq (x : Fin k) : Ms W x = missM W x := by
  unfold Ms missM degL nb lowProfile
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : W.G.Adj x u <;> by_cases h2 : W.deg u < 1 / 2 <;> simp only [h1, h2, ite_true, ite_false,
    true_and, false_and]

theorem Dt_eq : Dt W = DVal W := by
  rw [← high_miss_mass_eq_DVal]
  unfold Dt
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Ms_eq]; unfold highProfile
  by_cases h : W.deg x < 1 / 2 <;> simp only [h, ite_true, ite_false, not_true_eq_false, not_false_eq_true, zero_mul]

theorem Db_eq : Db W = bHeavy W := by
  unfold Db bHeavy
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Ms_eq]; unfold highProfile
  by_cases h : W.deg x < 1 / 2 <;> by_cases h' : W.lam / 3 ≤ missM W x <;>
    simp only [h, h', ite_true, ite_false, not_true_eq_false, not_false_eq_true, zero_mul, true_and,
      false_and, and_false]

theorem u_eq : ee W.G (lowProfile W) = W.uMass := by
  unfold WeightedK4Free.uMass; rw [W.edgeMass_eq]; congr 1; funext v; unfold lowProfile; split_ifs <;> simp

theorem w_eq : ee W.G (highProfile W) = W.wMass := by
  unfold WeightedK4Free.wMass; rw [W.edgeMass_eq]; congr 1; funext v; unfold highProfile; split_ifs <;> simp

theorem density_split : ee W.G (lowProfile W) + cr W.G (highProfile W) (lowProfile W)
    + ee W.G (highProfile W) = W.density / 2 := by
  rw [W.density_eq]
  have e : W.w = fun v => highProfile W v + lowProfile W v :=
    funext fun v => by rw [← low_high_add W v]; ring
  rw [e, ee_add']; ring

theorem Ms_le {B : Bounds} (hI : InBounds W B) {x : Fin k} (hx : ¬ W.deg x < 1 / 2) :
    Ms W x ≤ 1 / 2 - B.j0 := by
  have h1 : W.deg x = nb W.G (lowProfile W) x + nb W.G (highProfile W) x := by
    rw [W.deg_eq, ← nb_add]; congr 1; funext u; exact (low_high_add W u).symm
  have h2 : nb W.G (highProfile W) x = degH W x := by
    unfold degH nb highProfile
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : W.G.Adj x u <;> by_cases h2 : W.deg u < 1 / 2 <;> simp only [h1, h2, ite_true, ite_false,
      true_and, false_and, not_true_eq_false, not_false_eq_true]
  have h3 := hI.tx_lo x hx
  unfold tVal at h3
  unfold Ms
  push Not at hx
  linarith

/-- An independent part of the low profile of mass exactly `h - κ`. -/
theorem exists_indep {S : Finset (Fin k)} (hS : IsLowCover W S) {κ : ℝ} (hκ : coverWeight W S ≤ κ)
    (hκ' : κ < W.lam) : ∃ I : Fin k → ℝ, (∀ v, 0 ≤ I v) ∧ (∀ v, I v ≤ lowProfile W v) ∧
      ∑ v, I v = W.lam - κ ∧ ee W.G I = 0 := by
  let J : Fin k → ℝ := fun v => if v ∈ S then 0 else lowProfile W v
  have J0 : ∀ v, 0 ≤ J v := fun v => by
    simp only [J]; split_ifs; exacts [le_rfl, lowProfile_nonneg W v]
  have JL : ∀ v, J v ≤ lowProfile W v := fun v => by
    simp only [J]; split_ifs; exacts [lowProfile_nonneg W v, le_rfl]
  have mJ : ∑ v, J v = W.lam - coverWeight W S := by
    have e : coverWeight W S = ∑ v, if v ∈ S then lowProfile W v else 0 := by
      unfold coverWeight
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      refine Finset.sum_congr rfl fun v hv => ?_
      unfold lowProfile; rw [ite_eq_left (hS.1 v hv)]
    rw [e, ← lowProfile_mass W, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [J]; split_ifs <;> ring
  have hpos : 0 < ∑ v, J v := by rw [mJ]; linarith
  have hJe : ee W.G J = 0 := ee_zero W.G fun u v hu hv huv => by
    have g : ∀ v, J v ≠ 0 → v ∉ S ∧ W.deg v < 1 / 2 := fun v hv => by
      simp only [J] at hv
      by_cases h : v ∈ S
      · simp [h] at hv
      · rw [ite_eq_right h] at hv; exact ⟨h, lowProfile_support W v hv⟩
    rcases hS.2 u v huv (g u hu).2 (g v hv).2 with h | h
    exacts [(g u hu).1 h, (g v hv).1 h]
  have hr0 : 0 ≤ (W.lam - κ) / ∑ v, J v := div_nonneg (by linarith) hpos.le
  have hr1 : (W.lam - κ) / ∑ v, J v ≤ 1 := (div_le_one hpos).mpr (by rw [mJ]; linarith)
  refine ⟨fun v => (W.lam - κ) / (∑ v, J v) * J v, fun v => mul_nonneg hr0 (J0 v),
    fun v => (mul_le_of_le_one_left (J0 v) hr1).trans (JL v), ?_, ?_⟩
  · rw [← Finset.mul_sum]; field_simp
  · rw [ee_smul, hJe, mul_zero]

end Walk

open Walk in
set_option maxHeartbeats 1000000 in
theorem walk_refutes : WalkRefutesSpec := by
  intro k W B κ bh hF hI hκ0 hκl hlm hml h33 hb0 hbD hUc hmu2 L mStar mu F J0 P0 Ahi eta z0 B2
    hz0 hAc hw16 hout htest hcov hbH
  obtain ⟨S, hS, hSκ⟩ := hcov
  have hl := hI.h_lo; have hh1 := hI.h_hi; have hlh := hI.h_half; have h1 := hI.h_lt_one
  have hD : Dt W ≤ B.D_hi := by rw [Dt_eq]; exact hI.D_hi
  have hDb : Db W ≤ bh := by rw [Db_eq]; exact hbH
  have eL : L = B.l - κ := rfl
  have em : mStar = 1 / 2 - B.j0 := rfl
  have emu : mu = B.D_hi / L := rfl
  have eJ : J0 = min (2 * B.l ^ 2 / 9) (mStar * (B.l - mStar)) := rfl
  have eP : P0 = (1 - mu) * min ((B.l / 3 - κ) * (2 * B.l / 3)) ((mStar - κ) * (B.l - mStar)) / (4 * (B.h1 - κ)) := rfl
  have eA : Ahi = bh * (2 * B.D_hi - bh) / (2 * J0) := rfl
  have ee' : eta = (max 0 (B.D_hi - P0)) ^ 2 / J0 := rfl
  have ez : z0 = (4 * (cExt : ℝ) - 1 / 4) / 2 - eta := rfl
  have hout' : L < 1 / 2 → (4 * (cExt : ℝ) - 1 / 4) / 2 + B.D_hi ≤ (L - 1 / 4) / 2 ∧
      (max 0 (B.U / (2 * κ) - (L - 1 / 4))) ^ 2
        < (L - 1 / 4) ^ 2 + (4 * (cExt : ℝ) - 1 / 4) / 4 - Ahi := hout
  have htest' : B.w_lo + B.E / 2 - (4 * (cExt : ℝ) - 1 / 4) + mu ^ 2 / 4
      + RR (max 0 (mu * (1 - mu) / 4 - Ahi + eta)) z0 < 8 * (B.w_lo - Ahi) ^ 2 / (1 - B.l) ^ 2 := by
    refine lt_of_eq_of_lt ?_ htest
    change _ = B.w_lo + B.E / 2 - (4 * (cExt : ℝ) - 1 / 4) + mu ^ 2 / 4
      + max 0 (mu * (1 - mu) / 4 - Ahi + eta) + z0
      - Real.sqrt (z0 * (z0 + 2 * max 0 (mu * (1 - mu) / 4 - Ahi + eta)))
    unfold RR; ring
  clear hout htest
  clear_value B2 z0 eta Ahi P0 J0 F mu mStar L
  rw [← em] at hlm hml
  rw [← eL] at h33 hmu2
  rw [← emu] at hmu2
  have hLpos : 0 < L := by linarith
  have hJ0 : 0 < J0 := by
    rw [eJ]; exact lt_min (by have : 0 < B.l := by linarith
                              positivity) (mul_pos (by linarith) (by linarith))
  have hMs : ∀ x, ¬ W.deg x < 1 / 2 → Ms W x ≤ mStar := fun x hx => em ▸ Ms_le W hI hx
  have hMl : ∀ x, ¬ W.deg x < 1 / 2 → Ms W x < W.lam := fun x hx => by linarith [hMs x hx]
  obtain ⟨pivot, hpiv⟩ := exists_pivots W hMl
  obtain ⟨I, I0, IL, mI, hIe⟩ := exists_indep W hS hSκ (by linarith)
  have hbpos : 0 < W.lam - κ := by linarith
  have hJx : ∀ x, ¬ W.deg x < 1 / 2 → W.lam / 3 ≤ Ms W x → J0 ≤ Ms W x * (W.lam - Ms W x) := by
    intro x hx hB
    have h2 := conc (κ := 0) (h := W.lam) hB (hMs x hx)
    simp only [sub_zero] at h2
    refine le_trans ?_ h2
    rw [eJ]
    refine min_le_min ?_ (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    nlinarith
  have hp : ∀ x, ¬ W.deg x < 1 / 2 → (W.lam - Ms W x) * chg W pivot x ≤ before W x :=
    fun x hx => (hpiv x hx).2
  -- the total missing fraction of `I`
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = ∑ v, highProfile W v * (1 - nb W.G I v / (W.lam - κ)) := ⟨_, rfl⟩
  have hmI : ∀ v, 0 ≤ 1 - nb W.G I v / (W.lam - κ) := fun v => by
    have := nb_le_mass W.G I0 v
    rw [mI] at this
    have := (div_le_one hbpos).mpr this
    linarith
  have hμ0 : 0 ≤ μ := by
    rw [hμdef]; exact Finset.sum_nonneg fun v _ => mul_nonneg (highProfile_nonneg W v) (hmI v)
  have hμD : (W.lam - κ) * μ ≤ Dt W := by
    rw [hμdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have h2 := nb_le_mass W.G (x := fun v => lowProfile W v - I v) (fun v => sub_nonneg.mpr (IL v)) v
    rw [nb_sub, Finset.sum_sub_distrib, mI, lowProfile_mass] at h2
    have h3 : (W.lam - κ) * (highProfile W v * (1 - nb W.G I v / (W.lam - κ)))
        = highProfile W v * ((W.lam - κ) - nb W.G I v) := by field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by unfold Ms; linarith) (highProfile_nonneg W v)
  have hμmu : μ ≤ mu := by
    rw [emu, le_div_iff₀ hLpos]
    have := mul_le_mul_of_nonneg_right (by linarith : L ≤ W.lam - κ) hμ0
    linarith
  -- `P₀` against the net term
  have hq0 : 0 ≤ min ((B.l / 3 - κ) * (2 * B.l / 3)) ((mStar - κ) * (B.l - mStar)) :=
    le_min (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hP00 : 0 ≤ P0 := by
    rw [eP]; exact div_nonneg (mul_nonneg (by linarith) hq0) (by linarith)
  have hg : ∀ x, ¬ W.deg x < 1 / 2 → W.lam / 3 ≤ Ms W x →
      P0 ≤ (W.lam - Ms W x) * ((1 - μ) * (1 - nb W.G I x / (W.lam - κ)) / 4) := by
    intro x hx hB
    have h2 := conc (κ := κ) (h := W.lam) hB (hMs x hx)
    have h3 : min ((B.l / 3 - κ) * (2 * B.l / 3)) ((mStar - κ) * (B.l - mStar))
        ≤ (Ms W x - κ) * (W.lam - Ms W x) := by
      refine le_trans (min_le_min ?_ ?_) h2
      · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : (Ms W x - κ) / (W.lam - κ) ≤ 1 - nb W.G I x / (W.lam - κ) := by
      have h5 := nb_mono W.G IL x
      have h6 : 1 - nb W.G I x / (W.lam - κ) = ((W.lam - κ) - nb W.G I x) / (W.lam - κ) := by field_simp
      rw [h6]
      refine div_le_div_of_nonneg_right ?_ hbpos.le
      unfold Ms; linarith
    have hsx : 0 < W.lam - Ms W x := by linarith [hMl x hx]
    calc P0 ≤ (1 - μ) * ((Ms W x - κ) * (W.lam - Ms W x)) / (4 * (W.lam - κ)) := by
          rw [eP]
          exact div_le_div₀ (mul_nonneg (by linarith) (hq0.trans h3))
            (mul_le_mul (by linarith) h3 hq0 (by linarith)) (by linarith) (by linarith)
      _ = (W.lam - Ms W x) * ((1 - μ) * ((Ms W x - κ) / (W.lam - κ)) / 4) := by field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hsx.le
          have := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 1 - μ)
          linarith
  set R := graph W W.lam (Ms W) pivot with hR
  obtain ⟨A, hA⟩ : ∃ A, A = ee W.G (highProfile W) - ee R (highProfile W) := ⟨_, rfl⟩
  have hAA : A ≤ Ahi := by
    rw [hA, eA]; exact loss_total hJ0 hMl hJx hp hD hDb hbD
  have hDsum : ∑ v, highProfile W v * (W.lam - nb W.G (lowProfile W) v) = Dt W := rfl
  have hset : Setup W.G R (highProfile W) (lowProfile W) I W.lam (W.lam - κ) κ μ eta A (cExt : ℝ) :=
    { le := fun x y h => h.1
      H0 := highProfile_nonneg W
      I0 := I0
      IL := IL
      mH := highProfile_mass W
      mL := lowProfile_mass W
      mI := mI
      bpos := hbpos
      κpos := hκ0
      hbκ := by ring
      hhalf := by linarith
      hone := by linarith
      indep := hIe
      hμ := hμdef
      hA := hA
      net := by
        intro P hP0 hP
        have h2 := loss_net hJ0 hP00 hMl hJx hp
          (g := fun x => (1 - μ) * (1 - nb W.G I x / (W.lam - κ)) / 4)
          (fun x => div_nonneg (mul_nonneg (by linarith) (hmI x)) (by norm_num)) hg hD hP0 hP
        have e : ∑ x, P x * ((1 - μ) * (1 - nb W.G I x / (W.lam - κ)) / 4)
            = (1 - μ) * (∑ x, P x * (1 - nb W.G I x / (W.lam - κ))) / 4 := by
          rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [e] at h2
        rw [ee']; exact h2
      hz0 := by rw [← ez]; exact hz0
      hAc := by linarith
      outer := by
        intro hb2
        obtain ⟨g1, g2⟩ := hout' (by linarith)
        refine ⟨L - 1 / 4, B.U / (2 * κ), by linarith, by linarith, ?_, ?_, ?_⟩
        · rw [hDsum]
          linarith
        · rw [u_eq]; exact div_le_div_of_nonneg_right hI.u_hi (by linarith)
        · linarith }
  have hRA : ee R (highProfile W) = W.wMass - A := by rw [hA, w_eq]; ring
  have hwl := hI.w_lo
  have hepos : 0 < B.w_lo - Ahi := by
    have : 0 < (1 - B.l) ^ 2 := pow_pos (by linarith) 2
    linarith
  have htri : TriFreeOn R (highProfile W) :=
    graph_triFree W (lowProfile_nonneg W) (lowProfile_mass W) (lowProfile_support W) (fun x => rfl) pivot
      (fun x hx => (hpiv x hx).1) (highProfile_support W)
  have hav := walk_average hF hset (fun v => by rw [← low_high_add W v]; ring) htri (by rw [hRA]; linarith)
  rw [density_split, hRA] at hav
  refine final_num (F := 4 * (cExt : ℝ) - 1 / 4) (by linarith) (by linarith : 0 < 1 - W.lam) (by linarith) hwl hAA hI.e_hi
    hμ0 hμmu hmu2 hset.B1_nonneg.1 hz0 hw16 rfl ?_ htest'
  refine hav.trans (le_of_eq ?_)
  unfold PP eps
  rw [← ez]; ring

end DHK4.Cover
