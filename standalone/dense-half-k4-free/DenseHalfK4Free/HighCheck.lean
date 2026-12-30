module

public import DenseHalfK4Free.VertexCaps
public import DenseHalfK4Free.HighDefs

/-!
# Soundness of the kernel checker for `high.cert` (definitions in `HighDefs.lean`)
-/

@[expose] public section

namespace DenseHalfK4Free
namespace High

/-! ### Soundness -/

/-- `(a, b, 1)` is a nonnegative combination of the three vertices. -/
def InTri (p q r : Pt) (a b : ℝ) : Prop :=
  ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ a = α * p.x + β * q.x + γ * r.x ∧
    b = α * p.y + β * q.y + γ * r.y ∧ 1 = α * p.z + β * q.z + γ * r.z

theorem InTri.rot {p q r : Pt} {a b : ℝ} (h : InTri p q r a b) : InTri q r p a b := by
  obtain ⟨α, β, γ, h1, h2, h3, ha, hb, h1'⟩ := h
  exact ⟨β, γ, α, h2, h3, h1, by rw [ha]; ring, by rw [hb]; ring, by rw [h1']; ring⟩

theorem InTri.cut {p q r : Pt} {a b : ℝ} (h : InTri p q r a b) {s t : ℕ} (hs : 0 < s) (ht : 0 < t) :
    InTri p (cut s t p q) r a b ∨ InTri (High.cut s t p q) q r a b := by
  obtain ⟨α, β, γ, h1, h2, h3, ha, hb, h1'⟩ := h
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rcases le_total (β * s) (α * t) with hc | hc
  · left
    refine ⟨α - β * s / t, β / t, γ, ?_, by positivity, h3, ?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ ht']; exact hc
    · refine ha.trans ?_; simp only [High.cut]; push_cast; field_simp; ring
    · refine hb.trans ?_; simp only [High.cut]; push_cast; field_simp; ring
    · refine h1'.trans ?_; simp only [High.cut]; push_cast; field_simp; ring
  · right
    refine ⟨α / s, β - α * t / s, γ, by positivity, ?_, h3, ?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_iff₀ hs']; exact hc
    · refine ha.trans ?_; simp only [High.cut]; push_cast; field_simp; ring
    · refine hb.trans ?_; simp only [High.cut]; push_cast; field_simp; ring
    · refine h1'.trans ?_; simp only [High.cut]; push_cast; field_simp; ring

/-- A tree whose leaves all prove `P` on their triangle proves `P` on the root triangle. -/
theorem checkTree_sound {lf : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Pt → Pt → Pt → Bool} {P : ℝ → ℝ → Prop}
    (hlf : ∀ u1 u2 u3 n1 n2 n3 p q r a b, lf u1 u2 u3 n1 n2 n3 p q r = true → InTri p q r a b → P a b) :
    ∀ (t : Tree) (p q r : Pt), checkTree lf t p q r = true → ∀ a b, InTri p q r a b → P a b
  | .leaf u1 u2 u3 n1 n2 n3, p, q, r, h, a, b, hT => hlf _ _ _ _ _ _ _ _ _ a b h hT
  | .node i s t t1 t2, p, q, r, h, a, b, hT => by
    unfold checkTree at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, ht⟩, h⟩ := h
    have ih1 := checkTree_sound hlf t1
    have ih2 := checkTree_sound hlf t2
    split at h
    · rw [Bool.and_eq_true] at h
      rcases hT.cut hs ht with h' | h'
      exacts [ih1 _ _ _ h.1 _ _ h', ih2 _ _ _ h.2 _ _ h']
    · rw [Bool.and_eq_true] at h
      rcases hT.rot.cut hs ht with h' | h'
      exacts [ih1 _ _ _ h.1 _ _ h', ih2 _ _ _ h.2 _ _ h']
    · rw [Bool.and_eq_true] at h
      rcases hT.rot.rot.cut hs ht with h' | h'
      exacts [ih1 _ _ _ h.1 _ _ h', ih2 _ _ _ h.2 _ _ h']

/-- `m` and `λ` lie in the cell. -/
def Cell.Mem (c : Cell) (m l : ℝ) : Prop :=
  (c.m0 : ℝ) / 9007199254740992 ≤ m ∧ m ≤ (c.m1 : ℝ) / 9007199254740992 ∧
  (c.l0 : ℝ) / 1024 ≤ l ∧ l ≤ (c.l1 : ℝ) / 1024

/-- An affine function of `(m, λ)` that is `≤ 0` at the corners of a rectangle is `≤ 0` on it. -/
theorem corners {A X Y m0 m1 l0 l1 m l : ℝ} (hm0 : m0 ≤ m) (hm1 : m ≤ m1) (hl0 : l0 ≤ l) (hl1 : l ≤ l1)
    (h00 : A + m0 * X + l0 * Y ≤ 0) (h01 : A + m0 * X + l1 * Y ≤ 0)
    (h10 : A + m1 * X + l0 * Y ≤ 0) (h11 : A + m1 * X + l1 * Y ≤ 0) : A + m * X + l * Y ≤ 0 := by
  rcases le_total 0 X with hX | hX <;> rcases le_total 0 Y with hY | hY
  · have := mul_le_mul_of_nonneg_right hm1 hX; have := mul_le_mul_of_nonneg_right hl1 hY; linarith
  · have := mul_le_mul_of_nonneg_right hm1 hX; have := mul_le_mul_of_nonpos_right hl0 hY; linarith
  · have := mul_le_mul_of_nonpos_right hm0 hX; have := mul_le_mul_of_nonneg_right hl1 hY; linarith
  · have := mul_le_mul_of_nonpos_right hm0 hX; have := mul_le_mul_of_nonpos_right hl0 hY; linarith

/-- Twice the polar form of the (homogenized) leaf form. -/
noncomputable def pol (f : Form) (m l : ℝ) (p q : Pt) : ℝ :=
  2 * f.aa * (p.x * q.x) + f.ab * (p.x * q.y + p.y * q.x) + 2 * f.bb * (p.y * q.y)
    + f.az * (p.x * q.z + p.z * q.x) + f.bz * (p.y * q.z + p.z * q.y) + 2 * f.zz * (p.z * q.z)
    + m * (f.xd * ((p.x * q.z + p.z * q.x) + (p.y * q.z + p.z * q.y)) + 2 * f.xz * (p.z * q.z))
    + l * (f.yb * (p.y * q.z + p.z * q.y) + 2 * f.yz * (p.z * q.z))

theorem pairOK_sound {c : Cell} {f : Form} {p q : Pt} (h : pairOK c f p q = true) {m l : ℝ}
    (hc : c.Mem m l) : pol f m l p q ≤ 0 := by
  unfold pairOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩ := h
  obtain ⟨hm0, hm1, hl0, hl1⟩ := hc
  have h00' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.mpr h00
  have h01' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.mpr h01
  have h10' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.mpr h10
  have h11' : ((_ : ℤ) : ℝ) ≤ ((0 : ℤ) : ℝ) := Int.cast_le.mpr h11
  push_cast at h00' h01' h10' h11'
  unfold pol
  refine corners hm0 hm1 hl0 hl1 ?_ ?_ ?_ ?_ <;> linarith

theorem triOK_sound {c : Cell} {f : Form} {p q r : Pt} (h : triOK c f p q r = true) {m l a b : ℝ}
    (hc : c.Mem m l) (hT : InTri p q r a b) :
    f.aa * a ^ 2 + f.ab * (a * b) + f.bb * b ^ 2 + f.az * a + f.bz * b + f.zz
      + m * (f.xd * (a + b) + f.xz) + l * (f.yb * b + f.yz) ≤ 0 := by
  unfold triOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  obtain ⟨α, β, γ, hα, hβ, hγ, ha, hb, h1'⟩ := hT
  have p1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα hα) (pairOK_sound h1 hc)
  have p2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ hβ) (pairOK_sound h2 hc)
  have p3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hγ hγ) (pairOK_sound h3 hc)
  have p4 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα hβ) (pairOK_sound h4 hc)
  have p5 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα hγ) (pairOK_sound h5 hc)
  have p6 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ hγ) (pairOK_sound h6 hc)
  have key : ∀ w : ℝ, w = α * p.z + β * q.z + γ * r.z →
      f.aa * a ^ 2 + f.ab * (a * b) + f.bb * b ^ 2 + f.az * a * w + f.bz * b * w + f.zz * w ^ 2
        + m * (f.xd * (a + b) * w + f.xz * w ^ 2) + l * (f.yb * b * w + f.yz * w ^ 2)
      = 1 / 2 * (α * α * pol f m l p p) + 1 / 2 * (β * β * pol f m l q q) + 1 / 2 * (γ * γ * pol f m l r r)
        + α * β * pol f m l p q + α * γ * pol f m l p r + β * γ * pol f m l q r := by
    intro w hw
    rw [ha, hb, hw]; unfold pol; ring
  have := key 1 h1'
  simp only [one_pow, mul_one] at this
  linarith

/-- Real multipliers of a cell. -/
noncomputable def ry (y : ℤ) : ℝ := (y : ℝ) / 1048576

theorem leafL_sound {c : Cell} {u1 u2 u3 n1 n2 n3 : ℕ} {p q r : Pt}
    (h : leafL c u1 u2 u3 n1 n2 n3 p q r = true) {m l a b S : ℝ} (hc : c.Mem m l) (hbe : 0 ≤ c.be)
    (hT : InTri p q r a b) (hal : a ≤ l) (hbl : b ≤ 1 - l)
    (h1 : S ≤ (a + b) - (a + b) ^ 2 / 2) (h2 : S ≤ m / 2 + (a + b) ^ 2 / 4)
    (h4 : 49 / 100 ≤ a + b → S ≤ m / 2 + (a + b) ^ 2 / 4 - 850 / 3249 * (1 - (a + b)) ^ 2) :
    (a + b - m) - ry c.y3 * b - ry c.al * (b * (a + b)) - ry c.be * (a * (a + b) - S)
      + ry c.ga * (b ^ 2 / 4) ≤ -ry c.y0 := by
  unfold leafL at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hN, h49⟩, htri⟩ := h
  have hF := triOK_sound htri hc hT
  have hN' : (0 : ℝ) < u1 + u2 + u3 := by exact_mod_cast hN
  have hbe' : (0 : ℝ) ≤ ry c.be := div_nonneg (by exact_mod_cast hbe) (by norm_num)
  have g1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n1) (sub_nonneg.mpr hal)
  have g2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n2) (sub_nonneg.mpr hbl)
  have s1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) u1)
  have s2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) u2)
  have s3 : (u3 : ℝ) * S ≤ u3 * (m / 2 + (a + b) ^ 2 / 4 - 850 / 3249 * (1 - (a + b)) ^ 2) := by
    rcases h49 with h0 | ⟨⟨hp, hq⟩, hr⟩
    · simp [h0]
    · refine mul_le_mul_of_nonneg_left (h4 ?_) (Nat.cast_nonneg _)
      obtain ⟨α, β, γ, hα, hβ, hγ, ha, hb, h1'⟩ := hT
      unfold ge49 at hp hq hr
      rw [decide_eq_true_eq] at hp hq hr
      have hp' : (49 : ℝ) * p.z ≤ 100 * (p.x + p.y) := by exact_mod_cast hp
      have hq' : (49 : ℝ) * q.z ≤ 100 * (q.x + q.y) := by exact_mod_cast hq
      have hr' : (49 : ℝ) * r.z ≤ 100 * (r.x + r.y) := by exact_mod_cast hr
      have := mul_le_mul_of_nonneg_left hp' hα
      have := mul_le_mul_of_nonneg_left hq' hβ
      have := mul_le_mul_of_nonneg_left hr' hγ
      rw [ha, hb]; linarith
  have s := mul_le_mul_of_nonneg_left (add_le_add (add_le_add s1 s2) s3) hbe'
  -- the leaf form is the scaled combination
  have hid : (u1 + u2 + u3 : ℝ) * (ry c.y0 + ((a + b - m) - ry c.y3 * b - ry c.al * (b * (a + b))
        - ry c.be * (a * (a + b)) + ry c.ga * (b ^ 2 / 4)))
      + ry c.be * (u1 * ((a + b) - (a + b) ^ 2 / 2) + u2 * (m / 2 + (a + b) ^ 2 / 4)
        + u3 * (m / 2 + (a + b) ^ 2 / 4 - 850 / 3249 * (1 - (a + b)) ^ 2))
      + n1 * (l - a) + n2 * (1 - l - b) ≤ 0 := by
    have e : 27254587392 * ((u1 + u2 + u3 : ℝ) * (ry c.y0 + ((a + b - m) - ry c.y3 * b - ry c.al * (b * (a + b))
        - ry c.be * (a * (a + b)) + ry c.ga * (b ^ 2 / 4)))
      + ry c.be * (u1 * ((a + b) - (a + b) ^ 2 / 2) + u2 * (m / 2 + (a + b) ^ 2 / 4)
        + u3 * (m / 2 + (a + b) ^ 2 / 4 - 850 / 3249 * (1 - (a + b)) ^ 2))
      + n1 * (l - a) + n2 * (1 - l - b)) ≤ 0 := by
      refine le_of_eq_of_le ?_ hF
      simp only [formL, ry]; push_cast; ring
    linarith
  have hfin : (u1 + u2 + u3 : ℝ) * (ry c.y0 + ((a + b - m) - ry c.y3 * b - ry c.al * (b * (a + b))
        - ry c.be * (a * (a + b) - S) + ry c.ga * (b ^ 2 / 4))) ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_right hfin hN'
  linarith

theorem leafH_sound {c : Cell} {u1 u2 u3 n1 n2 n3 : ℕ} {p q r : Pt}
    (h : leafH c u1 u2 u3 n1 n2 n3 p q r = true) {m l a b S : ℝ} (hc : c.Mem m l) (hal' : 0 ≤ c.al)
    (hT : InTri p q r a b) (hal : a ≤ l) (hbl : b ≤ 1 - l) (hd : 1 / 2 ≤ a + b)
    (h1 : S ≤ (a + b) - (a + b) ^ 2 / 2) (h2 : S ≤ m / 2 + (a + b) ^ 2 / 4)
    (h3 : S ≤ (a + b) * (m - 151 / 25992)) :
    (a + b - m) + ry c.y3 * a - ry c.al * (b * (a + b) - S) - ry c.be * (a * (a + b))
      - ry c.ga * (b * (a - l / 2)) - ry c.ka * (b * (3 / 4 * b - (1 - l) / 2)) ≤ -ry c.y1 := by
  unfold leafH at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hN, htri⟩ := h
  have hF := triOK_sound htri hc hT
  have hN' : (0 : ℝ) < u1 + u2 + u3 := by exact_mod_cast hN
  have hal'' : (0 : ℝ) ≤ ry c.al := div_nonneg (by exact_mod_cast hal') (by norm_num)
  have g1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n1) (sub_nonneg.mpr hal)
  have g2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n2) (sub_nonneg.mpr hbl)
  have g3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n3) (sub_nonneg.mpr hd)
  have s1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) u1)
  have s2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) u2)
  have s3 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) u3)
  have s := mul_le_mul_of_nonneg_left (add_le_add (add_le_add s1 s2) s3) hal''
  have hid : (u1 + u2 + u3 : ℝ) * (ry c.y1 + ((a + b - m) + ry c.y3 * a - ry c.al * (b * (a + b))
        - ry c.be * (a * (a + b)) - ry c.ga * (b * (a - l / 2))
        - ry c.ka * (b * (3 / 4 * b - (1 - l) / 2))))
      + ry c.al * (u1 * ((a + b) - (a + b) ^ 2 / 2) + u2 * (m / 2 + (a + b) ^ 2 / 4)
        + u3 * ((a + b) * (m - 151 / 25992)))
      + n1 * (l - a) + n2 * (1 - l - b) + n3 * (a + b - 1 / 2) ≤ 0 := by
    have e : 27254587392 * ((u1 + u2 + u3 : ℝ) * (ry c.y1 + ((a + b - m) + ry c.y3 * a - ry c.al * (b * (a + b))
        - ry c.be * (a * (a + b)) - ry c.ga * (b * (a - l / 2))
        - ry c.ka * (b * (3 / 4 * b - (1 - l) / 2))))
      + ry c.al * (u1 * ((a + b) - (a + b) ^ 2 / 2) + u2 * (m / 2 + (a + b) ^ 2 / 4)
        + u3 * ((a + b) * (m - 151 / 25992)))
      + n1 * (l - a) + n2 * (1 - l - b) + n3 * (a + b - 1 / 2)) ≤ 0 := by
      refine le_of_eq_of_le ?_ hF
      simp only [formH, ry]; push_cast; ring
    linarith
  have hfin : (u1 + u2 + u3 : ℝ) * (ry c.y1 + ((a + b - m) + ry c.y3 * a - ry c.al * (b * (a + b) - S)
        - ry c.be * (a * (a + b)) - ry c.ga * (b * (a - l / 2))
        - ry c.ka * (b * (3 / 4 * b - (1 - l) / 2)))) ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_right hfin hN'
  linarith

/-- No weighted K4-free graph failing strictly at `c` has `(m, λ)` in the rectangle. -/
def Excluded (m0 m1 l0 l1 : ℤ) : Prop :=
  ∀ (k : ℕ) (W : WeightedK4Free k), W.FailsStrict (cExt : ℝ) →
    (m0 : ℝ) / 9007199254740992 ≤ W.density → W.density ≤ (m1 : ℝ) / 9007199254740992 →
    (l0 : ℝ) / 1024 ≤ W.lam → W.lam ≤ (l1 : ℝ) / 1024 → False

/-- **Soundness.** An accepted cell excludes every strictly failing weighted K4-free graph with `(m, λ)` in it. -/
theorem checkCell_sound {c : Cell} {tL tH : Tree} (h : checkCell c tL tH = true) :
    Excluded c.m0 c.m1 c.l0 c.l1 := by
  intro k W ⟨M, hM, hF⟩ hm0 hm1 hl0 hl1
  unfold checkCell at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hal, hbe⟩, hga⟩, hka⟩, hy0⟩, hy1⟩, hL⟩, hH⟩ := h
  have hc : c.Mem W.density W.lam := ⟨hm0, hm1, hl0, hl1⟩
  have pos : ∀ y : ℤ, 0 ≤ y → 0 ≤ ry y := fun y hy => div_nonneg (by exact_mod_cast hy) (by norm_num)
  refine W.dual_contradiction (ry c.y0) (ry c.y1) (ry c.y3) (ry c.al) (ry c.be) (ry c.ga) (ry c.ka)
    (pos _ hga) (pos _ hka) ?_ ?_ ?_
  · intro v _ hd
    have hsum := W.deg_eq_add v
    have := checkTree_sound (lf := leafL c)
      (P := fun a b => a = W.a v → b = W.b v →
        (a + b - W.density) - ry c.y3 * b - ry c.al * (b * (a + b)) - ry c.be * (a * (a + b) - W.S v)
          + ry c.ga * (b ^ 2 / 4) ≤ -ry c.y0)
      (fun u1 u2 u3 n1 n2 n3 p q r a b hl hT ha hb => by
        subst ha; subst hb
        refine leafL_sound hl hc hbe hT (W.a_le_lam v) (W.b_le v) ?_ ?_ ?_
        · rw [← hsum]; exact W.cap1 v
        · rw [← hsum]; exact W.cap2 v
        · rw [← hsum]; exact fun h49 => W.cap4 hF hM h49 hd)
      tL _ _ _ hL (W.a v) (W.b v)
      ⟨1 / 2 - W.a v - W.b v, W.a v, W.b v, by linarith, W.a_nonneg v, W.b_nonneg v,
        by simp only []; push_cast; ring, by simp only []; push_cast; ring, by simp only []; push_cast; ring⟩ rfl rfl
    unfold WeightedK4Free.thetaL
    rw [hsum]; exact this
  · intro v _ hd
    have hsum := W.deg_eq_add v
    have hd1 := W.deg_le_one v
    have := checkTree_sound (lf := leafH c)
      (P := fun a b => a = W.a v → b = W.b v →
        (a + b - W.density) + ry c.y3 * a - ry c.al * (b * (a + b) - W.S v) - ry c.be * (a * (a + b))
          - ry c.ga * (b * (a - W.lam / 2)) - ry c.ka * (b * (3 / 4 * b - (1 - W.lam) / 2)) ≤ -ry c.y1)
      (fun u1 u2 u3 n1 n2 n3 p q r a b hl hT ha hb => by
        subst ha; subst hb
        refine leafH_sound hl hc hal hT (W.a_le_lam v) (W.b_le v) (by rw [← hsum]; exact hd) ?_ ?_ ?_
        · rw [← hsum]; exact W.cap1 v
        · rw [← hsum]; exact W.cap2 v
        · rw [← hsum]; exact W.cap3 hF hM hd)
      tH _ _ _ hH (W.a v) (W.b v)
      ⟨1 - W.a v - W.b v, W.a v, W.b v, by linarith, W.a_nonneg v, W.b_nonneg v,
        by simp only []; push_cast; ring, by simp only []; push_cast; ring, by simp only []; push_cast; ring⟩ rfl rfl
    unfold WeightedK4Free.thetaH
    rw [hsum]; exact this
  · have h0 : (0 : ℝ) < c.y0 * c.l0 + c.y1 * (1024 - c.l0) := by exact_mod_cast hy0
    have h1 : (0 : ℝ) < c.y0 * c.l1 + c.y1 * (1024 - c.l1) := by exact_mod_cast hy1
    have hs : (0 : ℝ) < c.y0 * W.lam + c.y1 * (1 - W.lam) := by
      rcases le_total (c.y0 : ℝ) c.y1 with hy | hy
      · have := mul_le_mul_of_nonneg_left hl1 (sub_nonneg.mpr hy); linarith
      · have := mul_le_mul_of_nonneg_left hl0 (sub_nonneg.mpr hy); linarith
    unfold ry
    have : (c.y0 : ℝ) / 1048576 * W.lam + c.y1 / 1048576 * (1 - W.lam)
        = (c.y0 * W.lam + c.y1 * (1 - W.lam)) / 1048576 := by ring
    rw [this]; positivity

/-! ### Tiling: a guillotine tree of cells -/

theorem Excluded.joinM {m0 m m1 l0 l1 : ℤ} (h1 : Excluded m0 m l0 l1) (h2 : Excluded m m1 l0 l1) :
    Excluded m0 m1 l0 l1 := fun k W hF a b c d =>
  (le_total W.density ((m : ℝ) / 9007199254740992)).elim (fun h => h1 k W hF a h c d) fun h => h2 k W hF h b c d

theorem Excluded.joinL {m0 m1 l0 l l1 : ℤ} (h1 : Excluded m0 m1 l0 l) (h2 : Excluded m0 m1 l l1) :
    Excluded m0 m1 l0 l1 := fun k W hF a b c d =>
  (le_total W.lam ((l : ℝ) / 1024)).elim (fun h => h1 k W hF a b c h) fun h => h2 k W hF a b h d

theorem checkTiles_sound : ∀ (t : Tiles) (m0 m1 l0 l1 : ℤ), checkTiles t m0 m1 l0 l1 = true → Excluded m0 m1 l0 l1
  | .cell .., _, _, _, _, h => checkCell_sound h
  | .cutM m t1 t2, _, _, _, _, h => by
    unfold checkTiles at h; rw [Bool.and_eq_true] at h
    exact (checkTiles_sound t1 _ _ _ _ h.1).joinM (checkTiles_sound t2 _ _ _ _ h.2)
  | .cutL l t1 t2, _, _, _, _, h => by
    unfold checkTiles at h; rw [Bool.and_eq_true] at h
    exact (checkTiles_sound t1 _ _ _ _ h.1).joinL (checkTiles_sound t2 _ _ _ _ h.2)

end High
end DenseHalfK4Free
