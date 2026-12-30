module

public import H0Region.Part

/-! # The master inequality: what failure of every balanced split implies -/

@[expose] public section

namespace DenseHalfK4Free
namespace H0R

theorem div_step {W a E th R1 ν al : ℝ} (hW : 0 ≤ W) (hal : 0 < al) (ha : al ≤ a) (hth : 0 < th) (hR : 0 ≤ R1)
    (hν : W * (2 * E) ≤ ν * (8 * al ^ 2 * th)) (hν0 : 0 ≤ ν) :
    W ^ 2 * (2 * E * R1) / (8 * a * th) ≤ W * a * R1 * ν := by
  have ha0 : 0 < a := hal.trans_le ha
  rw [div_le_iff₀ (by positivity)]
  have h1 : al ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hal.le ha 2
  have h2 : W * (2 * E) ≤ ν * (8 * a ^ 2 * th) := hν.trans (by gcongr)
  have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hW hR)
  calc W ^ 2 * (2 * E * R1) = W * R1 * (W * (2 * E)) := by ring
    _ ≤ W * R1 * (ν * (8 * a ^ 2 * th)) := this
    _ = _ := by ring

theorem div_step2 {W W0 a th κ R1 al T0 : ℝ} (hal : 0 < al) (ha : al ≤ a) (hth : 0 < th) (hκ : 0 < κ)
    (hW : W ^ 2 * R1 ≤ (W - W0) * (16 * al ^ 2 * th * κ)) (hWW : W0 ≤ W) (hT : 0 ≤ T0) :
    W ^ 2 * (R1 * T0) / (16 * a ^ 2 * th * κ) ≤ (W - W0) * T0 := by
  have ha0 : 0 < a := hal.trans_le ha
  rw [div_le_iff₀ (by positivity)]
  have h1 : al ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hal.le ha 2
  have h2 : W ^ 2 * R1 ≤ (W - W0) * (16 * a ^ 2 * th * κ) := by
    refine hW.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)); gcongr
  have := mul_le_mul_of_nonneg_right h2 hT
  calc W ^ 2 * (R1 * T0) = W ^ 2 * R1 * T0 := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem master {k : ℕ} {W : WeightedK4Free k} (hF : W.FailsStrict (cExt : ℝ)) (S : Cut W) {Pi th al κ ν w w0 : ℝ}
    (hh : 1 / 2 < S.h) (hh1 : S.h < 1) (hDh : S.D ≤ S.h) (hb : BR S.h S.D S.E S.E2 Pi) (he : 0 < S.e)
    (hth : 0 < th) (hth1 : th ≤ 1) (hal : 0 < al) (ha : al * (1 - S.h) ≤ 2 * S.e) (hκ : 0 < κ) (hκ1 : κ < 2 * al)
    (hκ2 : 0 ≤ 5 * al ^ 2 - (4 * κ + (1 - S.h)) * al + κ ^ 2) (hκ3 : 4 * κ + (1 - S.h) ≤ 10 * al)
    (hw : 0 ≤ w) (hw0 : 0 ≤ w0) (hww : w0 ≤ w) (hν0 : 0 ≤ ν) (hν : w * (2 * S.E) ≤ ν * (8 * al ^ 2 * th))
    (hr : ∀ x, S.r0 x ≤ 2 * S.E) {R1 : ℝ} (hR : ∑ x, S.C x * S.r0 x = R1)
    (hw2 : w ^ 2 * R1 ≤ (w - w0) * (16 * al ^ 2 * th * κ)) :
    S.e * (850 / 3249 - 1 / 4 + (S.h - 1 / 2) ^ 2 + S.D - S.E - Pi) - 2 * S.e ^ 2
      + th * (8 * S.e ^ 3 / (1 - S.h) ^ 2)
      + (1 - th) * (8 / 125 * (1 - S.h) ^ 4 - 89 / 200 * (2 / 5 * (1 - S.h) ^ 4 - 2 * S.e * (1 - S.h) ^ 2))
      + w0 * (S.e * S.E) - w * (2 * S.e / (1 - S.h)) * R1 * (1 + ν) < 0 := by
  have hav := S.averaged hF hh hDh hb he
  set t := 1 - S.h with ht
  have ht0 : 0 < t := by linarith
  have htC : ∑ v, S.C v = t := S.massC
  set a := 2 * S.e / t with had
  have hat : a * t = 2 * ee S.R S.C := by rw [had]; field_simp; rfl
  have hala : al ≤ a := by rw [had, le_div_iff₀ ht0]; exact ha
  have ha0 : 0 < a := hal.trans_le hala
  have hr0 : ∀ x, 0 ≤ S.r0 x := fun x => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (S.Z0 z) (nb_nonneg W.G S.Z0 z)) (by split_ifs <;> norm_num)
  have hR0 : 0 ≤ R1 := hR ▸ Finset.sum_nonneg fun x _ => mul_nonneg (S.C0 x) (hr0 x)
  have hκa : a * t - a ^ 2 ≤ (2 * a - κ) ^ 2 := by
    have h1 : 0 ≤ (a - al) * (5 * (a + al) - (4 * κ + t)) := mul_nonneg (by linarith) (by linarith)
    have e : (2 * a - κ) ^ 2 - (a * t - a ^ 2)
        = (a - al) * (5 * (a + al) - (4 * κ + t)) + (5 * al ^ 2 - (4 * κ + t) * al + κ ^ 2) := by ring
    linarith
  have hT0 : 0 ≤ S.T0 := Finset.sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (S.C0 x) (nb_nonneg S.R S.C0 x)) (hr0 x)
  have hLR := lemmaR S.R S.C0 hr0 (s := w / (4 * a * th)) htC ht0 ha0.le hat hκ (by linarith) hκa
  have hLE := S.lemmaE
  have hL3 := lemma3 S.R S.C0 S.tri htC
  have hI := I2_nonneg S.R S.C0 S.tri
  have hR2 : ∑ v, S.C v * S.r0 v ^ 2 ≤ 2 * S.E * R1 := by
    rw [← hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hr x) (hr0 x)) (S.C0 x)
    linarith
  rw [hR] at hLR
  change a ^ 3 * t + 4 * a * (w / (4 * a * th)) * S.T0 - 2 * a * (w / (4 * a * th)) ^ 2 * (∑ v, S.C v * S.r0 v ^ 2)
    - 4 * a ^ 2 * (w / (4 * a * th)) * R1 - (w / (4 * a * th)) ^ 2 / κ * (R1 * S.T0) ≤ P4 S.R S.C at hLR
  have hLR2 := mul_le_mul_of_nonneg_left hLR hth.le
  have e1 : th * (a ^ 3 * t + 4 * a * (w / (4 * a * th)) * S.T0
      - 2 * a * (w / (4 * a * th)) ^ 2 * (∑ v, S.C v * S.r0 v ^ 2)
      - 4 * a ^ 2 * (w / (4 * a * th)) * R1 - (w / (4 * a * th)) ^ 2 / κ * (R1 * S.T0))
      = th * (a ^ 3 * t) + w * S.T0 - w ^ 2 * (∑ v, S.C v * S.r0 v ^ 2) / (8 * a * th) - w * a * R1
        - w ^ 2 * (R1 * S.T0) / (16 * a ^ 2 * th * κ) := by
    field_simp; ring
  rw [e1] at hLR2
  have s1 : w ^ 2 * (∑ v, S.C v * S.r0 v ^ 2) / (8 * a * th) ≤ w ^ 2 * (2 * S.E * R1) / (8 * a * th) := by gcongr
  have s2 := div_step hw hal hala hth hR0 hν hν0
  have s3 := div_step2 (T0 := S.T0) hal hala hth hκ hw2 hww hT0
  have s4 := mul_le_mul_of_nonneg_left hLE hw0
  have e2 : a ^ 3 * t = 8 * S.e ^ 3 / t ^ 2 := by rw [had]; field_simp; ring
  have s5 := mul_le_mul_of_nonneg_left hL3 (sub_nonneg.mpr hth1)
  have s6 := mul_nonneg hth.le hI
  rw [e2] at hLR2
  change _ + (1 - th) * (8 / 125 * t ^ 4 - 89 / 200 * (2 / 5 * t ^ 4 - 2 * ee S.R S.C * t ^ 2)) + _ - _ < 0
  linarith

end H0R
end DenseHalfK4Free
