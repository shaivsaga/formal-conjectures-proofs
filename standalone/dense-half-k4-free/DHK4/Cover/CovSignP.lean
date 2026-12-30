module

public import DHK4.Cover.CovPoly

/-! # Sign leaves of the COVER checker: integer tests and what they say about real numbers

Lengths are integers in units `10⁻⁶`; `G, K, γ`, savings and roots are in units `10⁻¹²`. -/

@[expose] public section

namespace DHK4.Cover.Cov
open DHK4.Profile.Ck

noncomputable def m1 (z : ℤ) : ℝ := (z : ℝ) / 1000000
noncomputable def m2 (z : ℤ) : ℝ := (z : ℝ) / 1000000000000
theorem of1 (z : ℤ) : (z : ℝ) = 1000000 * m1 z := by unfold m1; ring
theorem of2 (z : ℤ) : (z : ℝ) = 1000000000000 * m2 z := by unfold m2; ring

/-! ## The two test polynomials -/

/-- Shortened root: `B D core - (1 + p Y j) ((K B + G f) D - c₃ (E B + G) P f²)` with `D = σ B² + c₂ P f`. -/
def pS (u al be pr g cs G K E c2 c3 P j x B Y f : Int) : Int :=
  let D := cs * (B * B) + c2 * (P * f)
  u * (B * D) * (x * Y - (al * x + be * Y) + g) -
    (u + pr * (Y * j)) * ((K * B + G * f) * D - c3 * ((E * B + G) * (P * (f * f))))
noncomputable def rS (al be pr g cs G K E c2 c3 P j x B Y f : ℝ) : ℝ :=
  (B * (cs * (B * B) + c2 * (P * f))) * (x * Y - (al * x + be * Y) + g) -
    (1 + pr * (Y * j)) * ((K * B + G * f) * (cs * (B * B) + c2 * (P * f)) - c3 * ((E * B + G) * (P * (f * f))))
/-- Unshortened root: `B core - (1 + p Y j) (K B + G f)`. -/
def pF (u al be pr g G K j x B Y f : Int) : Int :=
  u * B * (x * Y - (al * x + be * Y) + g) - (u + pr * (Y * j)) * (K * B + G * f)
noncomputable def rF (al be pr g G K j x B Y f : ℝ) : ℝ :=
  B * (x * Y - (al * x + be * Y) + g) - (1 + pr * (Y * j)) * (K * B + G * f)

section spec
variable {u al be pr g cs G K E c2 c3 P j x B Y f : ℤ} {M al' be' pr' g' cs' G' K' E' P' j' x' B' Y' f' : ℝ}

theorem pS_spec (hu : (u : ℝ) = M ^ 3) (h1 : (al : ℝ) = M * al') (h2 : (be : ℝ) = M * be') (h3 : (pr : ℝ) = M * pr')
    (h4 : (g : ℝ) = M ^ 2 * g') (h5 : (cs : ℝ) = M * cs') (h6 : (G : ℝ) = M ^ 2 * G') (h7 : (K : ℝ) = M ^ 2 * K')
    (h8 : (E : ℝ) = M * E') (h9 : (P : ℝ) = M ^ 2 * P') (h10 : (j : ℝ) = M * j') (h11 : (x : ℝ) = M * x')
    (h12 : (B : ℝ) = M * B') (h13 : (Y : ℝ) = M * Y') (h14 : (f : ℝ) = M * f') :
    (pS u al be pr g cs G K E c2 c3 P j x B Y f : ℝ) = M ^ 9 * rS al' be' pr' g' cs' G' K' E' c2 c3 P' j' x' B' Y' f' := by
  unfold pS rS
  push_cast
  rw [hu, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  ring

theorem pF_spec (hu : (u : ℝ) = M ^ 3) (h1 : (al : ℝ) = M * al') (h2 : (be : ℝ) = M * be') (h3 : (pr : ℝ) = M * pr')
    (h4 : (g : ℝ) = M ^ 2 * g') (h6 : (G : ℝ) = M ^ 2 * G') (h7 : (K : ℝ) = M ^ 2 * K')
    (h10 : (j : ℝ) = M * j') (h11 : (x : ℝ) = M * x')
    (h12 : (B : ℝ) = M * B') (h13 : (Y : ℝ) = M * Y') (h14 : (f : ℝ) = M * f') :
    (pF u al be pr g G K j x B Y f : ℝ) = M ^ 6 * rF al' be' pr' g' G' K' j' x' B' Y' f' := by
  unfold pF rF
  push_cast
  rw [hu, h1, h2, h3, h4, h6, h7, h10, h11, h12, h13, h14]
  ring
end spec

section deg
variable {al be pr g cs G K E c2 c3 : ℝ} {P j x B Y f : ℝ → ℝ}
theorem Dg.cg {d : ℕ} {f g : ℝ → ℝ} (h : Dg d f) (e : ∀ t, g t = f t) : Dg d g := by
  rwa [show g = f from funext e]

theorem core_dg (hx : Dg 1 x) (hY : Dg 1 Y) : Dg 2 (fun t => x t * Y t - (al * x t + be * Y t) + g) :=
  ((hx.mul hY).sub (((Dg.con al 1).mul hx).add ((Dg.con be 1).mul hY))).add (Dg.con g 2)

theorem rS_dg6 (hP : Dg 1 P) (hj : Dg 1 j) (hx : Dg 1 x) (hB : Dg 1 B) (hY : Dg 1 Y) (hf : Dg 1 f) :
    Dg 6 (fun t => rS al be pr g cs G K E c2 c3 (P t) (j t) (x t) (B t) (Y t) (f t)) := by
  have hD : Dg 2 (fun t => cs * (B t * B t) + c2 * (P t * f t)) :=
    ((Dg.con cs 0).mul (hB.mul hB)).add ((Dg.con c2 0).mul (hP.mul hf))
  have h1 := ((hB.mul hD).mul (core_dg (al := al) (be := be) (g := g) hx hY)).mono (by norm_num : 1 + 2 + 2 ≤ 6)
  have h2 : Dg 2 (fun t => 1 + pr * (Y t * j t)) := (Dg.con 1 2).add ((Dg.con pr 0).mul (hY.mul hj))
  have h3 : Dg 1 (fun t => K * B t + G * f t) := ((Dg.con K 0).mul hB).add ((Dg.con G 0).mul hf)
  have h4 : Dg 1 (fun t => E * B t + G) := ((Dg.con E 0).mul hB).add (Dg.con G 1)
  have h5 := (Dg.con c3 0).mul (h4.mul (hP.mul (hf.mul hf)))
  exact h1.sub (h2.mul (((h3.mul hD).mono (by norm_num : 1 + 2 ≤ 4)).sub h5))

theorem rS_dg3 {P j B : ℝ} (hx : Dg 1 x) (hY : Dg 1 Y) (hf : Dg 1 f) :
    Dg 3 (fun t => rS al be pr g cs G K E c2 c3 P j (x t) B (Y t) (f t)) := by
  have hD : Dg 1 (fun t => cs * (B * B) + c2 * (P * f t)) :=
    (Dg.con _ 1).add ((Dg.con c2 0).mul ((Dg.con P 0).mul hf))
  have h1 := ((Dg.con B 0).mul hD).mul (core_dg (al := al) (be := be) (g := g) hx hY)
  have h2 : Dg 1 (fun t => 1 + pr * (Y t * j)) := (Dg.con 1 1).add ((Dg.con pr 0).mul (hY.mul (Dg.con j 0)))
  have h3 : Dg 1 (fun t => K * B + G * f t) := (Dg.con _ 1).add ((Dg.con G 0).mul hf)
  have h5 := (Dg.con c3 0).mul ((Dg.con (E * B + G) 0).mul ((Dg.con P 0).mul (hf.mul hf)))
  exact h1.sub (h2.mul ((h3.mul hD).sub h5))

theorem rF_dg3 (hj : Dg 1 j) (hx : Dg 1 x) (hB : Dg 1 B) (hY : Dg 1 Y) (hf : Dg 1 f) :
    Dg 3 (fun t => rF al be pr g G K (j t) (x t) (B t) (Y t) (f t)) := by
  have h2 : Dg 2 (fun t => 1 + pr * (Y t * j t)) := (Dg.con 1 2).add ((Dg.con pr 0).mul (hY.mul hj))
  have h3 : Dg 1 (fun t => K * B t + G * f t) := ((Dg.con K 0).mul hB).add ((Dg.con G 0).mul hf)
  exact (hB.mul (core_dg hx hY)).sub (h2.mul h3)

theorem rF_dg2 {j B : ℝ} (hx : Dg 1 x) (hY : Dg 1 Y) (hf : Dg 1 f) :
    Dg 2 (fun t => rF al be pr g G K j (x t) B (Y t) (f t)) := by
  have h2 : Dg 1 (fun t => 1 + pr * (Y t * j)) := (Dg.con 1 1).add ((Dg.con pr 0).mul (hY.mul (Dg.con j 0)))
  have h3 : Dg 1 (fun t => K * B + G * f t) := (Dg.con _ 1).add ((Dg.con G 0).mul hf)
  exact ((Dg.con B 0).mul (core_dg hx hY)).sub (h2.mul h3)
end deg

/-! ## The integer sampling -/

/-- One row of samples in `x`, at `n = 3 n₃`, in units `1/(18·10⁶)`. -/
def rowS (al be pr g r cs G K E J c2 c3 X6 : Int) (neg : Bool) (n3 P : Int) : R4 :=
  let L := bif neg then 0 else n3
  let p := fun x : Int => pS 5832000000000000000000 al be pr g cs G K E c2 c3 P (2 * (3 * n3) + J) x (9000000 - 3 * n3)
    (x - 3 * n3) (r - x)
  ⟨p (3 * L), p (2 * L + X6), p (L + 2 * X6), p (3 * X6)⟩

/-- The shortened test for `n ∈ [a, b]`, saving from `pa` to `pb`, and `η = d/v`. -/
def shT (al be pr g X r sl G K E J a b pa pb d v : Int) : Bool :=
  let R := fun i j : Int => rowS (18 * al) (18 * be) (18 * pr) (324 * g) (18 * r) ((d + v) * (d + v) * (18 * sl))
    (324 * G) (324 * K) (18 * E) (18 * J) (4 * d * (d + v)) (4 * d * v) (6 * X) (nn (-b)) (i * a + j * b)
    (54 * (i * pa + j * pb))
  pos63 (R 6 0) (R 5 1) (R 4 2) (R 3 3) (R 2 4) (R 1 5) (R 0 6)

/-- One row of samples in `x`, at `n = 2 m`, in units `1/(6·10⁶)`. The price factor uses `z n + J`. -/
def rowF (al be pr g r G K z J X3 : Int) (neg : Bool) (m : Int) : R3 :=
  let L := bif neg then 0 else m
  let p := fun x : Int => pF 216000000000000000000 al be pr g G K (z * (2 * m) + J) x (3000000 - 2 * m) (x - 2 * m) (r - x)
  ⟨p (2 * L), p (L + X3), p (2 * X3)⟩

def flT (al be pr g X r G K z J a b : Int) : Bool :=
  let R := fun i j : Int => rowF (6 * al) (6 * be) (6 * pr) (36 * g) (6 * r) (36 * G) (36 * K) z (6 * J) (3 * X) (nn (-b))
    (i * a + j * b)
  pos32 (R 3 0) (R 2 1) (R 1 2) (R 0 3)

/-- The lower end of `x`. -/
noncomputable def lx (neg : Bool) (n : ℝ) : ℝ := bif neg then 0 else n

theorem lx_dg {neg : Bool} {n : ℝ → ℝ} (h : Dg 1 n) (X t : ℝ) : Dg 1 (fun s => lx neg (n s) + (X - lx neg (n s)) * t) := by
  cases neg
  · exact ((h.mul (Dg.con (1 - t) 0)).add (Dg.con (X * t) 1)).cg fun s => by simp only [lx, Bool.cond_false]; ring
  · exact (Dg.con (X * t) 1).cg fun s => by simp only [lx, Bool.cond_true]; ring

theorem lx_spec {neg : Bool} {n3 : ℤ} {c n' : ℝ} (h : c * n3 = 18000000 * n') :
    c * ((bif neg then 0 else n3 : ℤ) : ℝ) = 18000000 * lx neg n' := by
  cases neg
  · simpa only [lx, Bool.cond_false] using h
  · simp only [lx, Bool.cond_true, Int.cast_zero, mul_zero]

theorem lx_spec' {neg : Bool} {n3 : ℤ} {c n' : ℝ} (h : c * n3 = 6000000 * n') :
    c * ((bif neg then 0 else n3 : ℤ) : ℝ) = 6000000 * lx neg n' := by
  cases neg
  · simpa only [lx, Bool.cond_false] using h
  · simp only [lx, Bool.cond_true, Int.cast_zero, mul_zero]

theorem rowS_spec {al be pr g r cs G K E J c2 c3 X6 n3 P : ℤ} {al' be' pr' g' r' cs' G' K' E' J' X' n' P' : ℝ} (neg : Bool)
    (h1 : (al : ℝ) = 18000000 * al') (h2 : (be : ℝ) = 18000000 * be') (h3 : (pr : ℝ) = 18000000 * pr')
    (h4 : (g : ℝ) = 18000000 ^ 2 * g') (h5 : (cs : ℝ) = 18000000 * cs') (h6 : (G : ℝ) = 18000000 ^ 2 * G')
    (h7 : (K : ℝ) = 18000000 ^ 2 * K') (h8 : (E : ℝ) = 18000000 * E') (h9 : (P : ℝ) = 18000000 ^ 2 * P')
    (hr : (r : ℝ) = 18000000 * r') (hJ : (J : ℝ) = 18000000 * J') (hX : 3 * (X6 : ℝ) = 18000000 * X')
    (hn : 3 * (n3 : ℝ) = 18000000 * n') :
    Row (rowS al be pr g r cs G K E J c2 c3 X6 neg n3 P) (18000000 ^ 9) (fun t =>
      rS al' be' pr' g' cs' G' K' E' c2 c3 P' (2 * n' + J') (lx neg n' + (X' - lx neg n') * t) (1 / 2 - n')
        (lx neg n' + (X' - lx neg n') * t - n') (r' - (lx neg n' + (X' - lx neg n') * t))) := by
  have hL := lx_spec (neg := neg) hn
  constructor <;>
  · simp only [rowS]
    refine pS_spec (by norm_num) h1 h2 h3 h4 h5 h6 h7 h8 h9 ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith

theorem rowF_spec {al be pr g r G K z J X3 m : ℤ} {al' be' pr' g' r' G' K' J' X' n' : ℝ} (neg : Bool)
    (h1 : (al : ℝ) = 6000000 * al') (h2 : (be : ℝ) = 6000000 * be') (h3 : (pr : ℝ) = 6000000 * pr')
    (h4 : (g : ℝ) = 6000000 ^ 2 * g') (h6 : (G : ℝ) = 6000000 ^ 2 * G') (h7 : (K : ℝ) = 6000000 ^ 2 * K')
    (hr : (r : ℝ) = 6000000 * r') (hJ : (J : ℝ) = 6000000 * J') (hX : 2 * (X3 : ℝ) = 6000000 * X')
    (hn : 2 * (m : ℝ) = 6000000 * n') :
    Row3 (rowF al be pr g r G K z J X3 neg m) (6000000 ^ 6) (fun t =>
      rF al' be' pr' g' G' K' (z * n' + J') (lx neg n' + (X' - lx neg n') * t) (1 / 2 - n')
        (lx neg n' + (X' - lx neg n') * t - n') (r' - (lx neg n' + (X' - lx neg n') * t))) := by
  have hL := lx_spec' (neg := neg) hn
  have hz : (z : ℝ) * (2 * m) + J = 6000000 * (z * n' + J') := by rw [hn, hJ]; ring
  constructor <;>
  · simp only [rowF]
    refine pF_spec (by norm_num) h1 h2 h3 h4 h6 h7 ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith

theorem exT {L X x : ℝ} (h1 : L ≤ x) (h2 : x ≤ X) : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = L + (X - L) * t := by
  rcases (h1.trans h2).eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hp := sub_pos.mpr h
    exact ⟨(x - L) / (X - L), div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith),
      by rw [mul_div_cancel₀ _ hp.ne']; ring⟩

theorem lx_le (b : ℤ) {n x : ℝ} (hx0 : 0 ≤ x) (hnx : n ≤ x) :
    lx (nn (-b)) n ≤ x := by
  cases h : nn (-b)
  · exact hnx
  · exact hx0

theorem shT_sound {al be pr g X r sl G K E J a b pa pb d v : ℤ}
    (h : shT al be pr g X r sl G K E J a b pa pb d v = true) {s x n : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hn : n = m1 a + (m1 b - m1 a) * s) (hx0 : 0 ≤ x) (hnx : n ≤ x) (hxX : x ≤ m1 X) :
    0 < rS (m1 al) (m1 be) (m1 pr) (m2 g) (((d : ℝ) + v) ^ 2 * m1 sl) (m2 G) (m2 K) (m1 E) (4 * d * (d + v)) (4 * d * v)
      (m2 pa + (m2 pb - m2 pa) * s) (2 * n + m1 J) x (1 / 2 - n) (x - n) (m1 r - x) := by
  obtain ⟨t, t0, t1, ht⟩ := exT (lx_le b hx0 hnx) hxX
  have R : ∀ (i j : ℤ) (q : ℝ), (i : ℝ) = 6 - 6 * q → (j : ℝ) = 6 * q → _ := fun i j q hi hj =>
    rowS_spec (al := 18 * al) (be := 18 * be) (pr := 18 * pr) (g := 324 * g) (r := 18 * r)
      (cs := (d + v) * (d + v) * (18 * sl)) (G := 324 * G) (K := 324 * K) (E := 18 * E) (J := 18 * J)
      (c2 := 4 * d * (d + v)) (c3 := 4 * d * v) (X6 := 6 * X) (n3 := i * a + j * b) (P := 54 * (i * pa + j * pb))
      (al' := m1 al) (be' := m1 be) (pr' := m1 pr) (g' := m2 g) (r' := m1 r) (cs' := ((d : ℝ) + v) ^ 2 * m1 sl)
      (G' := m2 G) (K' := m2 K) (E' := m1 E) (J' := m1 J) (X' := m1 X) (n' := m1 a + (m1 b - m1 a) * q)
      (P' := m2 pa + (m2 pb - m2 pa) * q) (nn (-b))
      (by unfold m1; push_cast; ring) (by unfold m1; push_cast; ring) (by unfold m1; push_cast; ring)
      (by unfold m2; push_cast; ring) (by unfold m1; push_cast; ring) (by unfold m2; push_cast; ring)
      (by unfold m2; push_cast; ring) (by unfold m1; push_cast; ring)
      (by unfold m2; push_cast; rw [hi, hj]; ring) (by unfold m1; push_cast; ring) (by unfold m1; push_cast; ring)
      (by unfold m1; push_cast; ring) (by unfold m1; push_cast; rw [hi, hj]; ring)
  have hN : Dg 1 (fun q => m1 a + (m1 b - m1 a) * q) := Dg.lin _ _
  have key := pos63_sound h (k := 18000000 ^ 9) (by positivity)
    (F := fun q t => rS (m1 al) (m1 be) (m1 pr) (m2 g) (((d : ℝ) + v) ^ 2 * m1 sl) (m2 G) (m2 K) (m1 E)
      ((4 * d * (d + v) : ℤ) : ℝ) ((4 * d * v : ℤ) : ℝ) (m2 pa + (m2 pb - m2 pa) * q) (2 * (m1 a + (m1 b - m1 a) * q) + m1 J)
      (lx (nn (-b)) (m1 a + (m1 b - m1 a) * q) + (m1 X - lx (nn (-b)) (m1 a + (m1 b - m1 a) * q)) * t)
      (1 / 2 - (m1 a + (m1 b - m1 a) * q))
      (lx (nn (-b)) (m1 a + (m1 b - m1 a) * q) + (m1 X - lx (nn (-b)) (m1 a + (m1 b - m1 a) * q)) * t
        - (m1 a + (m1 b - m1 a) * q))
      (m1 r - (lx (nn (-b)) (m1 a + (m1 b - m1 a) * q) + (m1 X - lx (nn (-b)) (m1 a + (m1 b - m1 a) * q)) * t)))
    (fun q => rS_dg3 (Dg.lin _ _) ((Dg.lin _ _).sub (Dg.con _ 1)) ((Dg.con _ 1).sub (Dg.lin _ _)))
    (fun t => rS_dg6 (Dg.lin _ _) (((Dg.con 2 0).mul hN).add (Dg.con _ 1)) (lx_dg hN _ t) ((Dg.con _ 1).sub hN)
      ((lx_dg hN _ t).sub hN) ((Dg.con _ 1).sub (lx_dg hN _ t)))
    (R 6 0 0 (by norm_num) (by norm_num)) (R 5 1 (1 / 6) (by norm_num) (by norm_num))
    (R 4 2 (2 / 6) (by norm_num) (by norm_num)) (R 3 3 (3 / 6) (by norm_num) (by norm_num))
    (R 2 4 (4 / 6) (by norm_num) (by norm_num)) (R 1 5 (5 / 6) (by norm_num) (by norm_num))
    (R 0 6 1 (by norm_num) (by norm_num)) s0 s1 t0 t1
  rw [← hn, ← ht] at key
  push_cast at key
  exact key

theorem flT_sound {al be pr g X r G K z J a b : ℤ}
    (h : flT al be pr g X r G K z J a b = true) {s x n : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hn : n = m1 a + (m1 b - m1 a) * s) (hx0 : 0 ≤ x) (hnx : n ≤ x) (hxX : x ≤ m1 X) :
    0 < rF (m1 al) (m1 be) (m1 pr) (m2 g) (m2 G) (m2 K) (z * n + m1 J) x (1 / 2 - n) (x - n) (m1 r - x) := by
  obtain ⟨t, t0, t1, ht⟩ := exT (lx_le b hx0 hnx) hxX
  have R : ∀ (i j : ℤ) (q : ℝ), (i : ℝ) = 3 - 3 * q → (j : ℝ) = 3 * q → _ := fun i j q hi hj =>
    rowF_spec (al := 6 * al) (be := 6 * be) (pr := 6 * pr) (g := 36 * g) (r := 6 * r) (G := 36 * G) (K := 36 * K)
      (z := z) (J := 6 * J) (X3 := 3 * X) (m := i * a + j * b)
      (al' := m1 al) (be' := m1 be) (pr' := m1 pr) (g' := m2 g) (r' := m1 r)
      (G' := m2 G) (K' := m2 K) (J' := m1 J) (X' := m1 X) (n' := m1 a + (m1 b - m1 a) * q) (nn (-b))
      (by unfold m1; push_cast; ring) (by unfold m1; push_cast; ring) (by unfold m1; push_cast; ring)
      (by unfold m2; push_cast; ring) (by unfold m2; push_cast; ring) (by unfold m2; push_cast; ring)
      (by unfold m1; push_cast; ring) (by unfold m1; push_cast; ring)
      (by unfold m1; push_cast; ring) (by unfold m1; push_cast; rw [hi, hj]; ring)
  have hN : Dg 1 (fun q => m1 a + (m1 b - m1 a) * q) := Dg.lin _ _
  have key := pos32_sound h (k := 6000000 ^ 6) (by positivity)
    (F := fun q t => rF (m1 al) (m1 be) (m1 pr) (m2 g) (m2 G) (m2 K) (z * (m1 a + (m1 b - m1 a) * q) + m1 J)
      (lx (nn (-b)) (m1 a + (m1 b - m1 a) * q) + (m1 X - lx (nn (-b)) (m1 a + (m1 b - m1 a) * q)) * t)
      (1 / 2 - (m1 a + (m1 b - m1 a) * q))
      (lx (nn (-b)) (m1 a + (m1 b - m1 a) * q) + (m1 X - lx (nn (-b)) (m1 a + (m1 b - m1 a) * q)) * t
        - (m1 a + (m1 b - m1 a) * q))
      (m1 r - (lx (nn (-b)) (m1 a + (m1 b - m1 a) * q) + (m1 X - lx (nn (-b)) (m1 a + (m1 b - m1 a) * q)) * t)))
    (fun q => rF_dg2 (Dg.lin _ _) ((Dg.lin _ _).sub (Dg.con _ 1)) ((Dg.con _ 1).sub (Dg.lin _ _)))
    (fun t => rF_dg3 (((Dg.con _ 0).mul hN).add (Dg.con _ 1)) (lx_dg hN _ t) ((Dg.con _ 1).sub hN)
      ((lx_dg hN _ t).sub hN) ((Dg.con _ 1).sub (lx_dg hN _ t)))
    (R 3 0 0 (by norm_num) (by norm_num)) (R 2 1 (1 / 3) (by norm_num) (by norm_num))
    (R 1 2 (2 / 3) (by norm_num) (by norm_num)) (R 0 3 1 (by norm_num) (by norm_num)) s0 s1 t0 t1
  rw [← hn, ← ht] at key
  exact key

/-! ## The zero endpoint -/

theorem aff {p q s0 s1 s : ℝ} (h0 : 0 < p + q * s0) (h1 : 0 < p + q * s1) (a : s0 ≤ s) (b : s ≤ s1) : 0 < p + q * s := by
  rcases le_total 0 q with h | h
  · linarith [mul_nonneg h (sub_nonneg.mpr a)]
  · linarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr b)]

def zt (al be g A X : Int) : Bool :=
  let c := g - be * A
  let v := al + be - A
  ps (g - al * X) && ps c && (nn (-v) || (nn (v - 2 * X) && ps (c + X * (X - v))) || ps (4 * c - v * v))

theorem zt_sound {al be g A X : ℤ} (hal : 0 ≤ al) (h : zt al be g A X = true) {x n : ℝ} (hx0 : 0 ≤ x) (hxX : x ≤ m1 X)
    (hn : -m1 A ≤ n) (hnx : n ≤ x) : 0 < x * (x - n) - (m1 al * x + m1 be * (x - n)) + m2 g := by
  simp only [zt, Bool.and_eq_true, Bool.or_eq_true, ps_iff, nn_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1 : (0 : ℝ) < g - al * X := by exact_mod_cast h1
  have h2 : (0 : ℝ) < g - be * A := by exact_mod_cast h2
  rw [of2 g, of1 al, of1 X] at h1
  rw [of2 g, of1 be, of1 A] at h2
  have hal' : 0 ≤ m1 al := by unfold m1; have : (0 : ℝ) ≤ al := by exact_mod_cast hal
                              positivity
  have e1 : 0 < (x * x - (m1 al + m1 be) * x + m2 g) + (m1 be - x) * x := by
    linarith [mul_nonneg hal' (sub_nonneg.mpr hxX)]
  have e0 : 0 < (x * x - (m1 al + m1 be) * x + m2 g) + (m1 be - x) * (-m1 A) := by
    obtain ⟨v, hv⟩ : ∃ v, v = m1 al + m1 be - m1 A := ⟨_, rfl⟩
    suffices 0 < x * x - v * x + (m2 g - m1 be * m1 A) by rw [hv] at this; linarith
    rcases h3 with (h3 | ⟨h3, h4⟩) | h3
    · have h3 : (0 : ℝ) ≤ -(al + be - A) := by exact_mod_cast h3
      rw [of1 al, of1 be, of1 A] at h3
      have h3 : 0 ≤ -v := by rw [hv]; linarith
      linarith [mul_nonneg h3 hx0, mul_self_nonneg x]
    · have h3 : (0 : ℝ) ≤ al + be - A - 2 * X := by exact_mod_cast h3
      have h4 : (0 : ℝ) < g - be * A + X * (X - (al + be - A)) := by exact_mod_cast h4
      rw [of1 al, of1 be, of1 A, of1 X] at h3
      rw [of2 g, of1 al, of1 be, of1 A, of1 X] at h4
      have h3 : 2 * m1 X ≤ v := by rw [hv]; linarith
      have h4 : 0 < m2 g - m1 be * m1 A + m1 X * (m1 X - v) := by rw [hv]; linarith
      linarith [mul_nonneg (sub_nonneg.mpr hxX) (by linarith : 0 ≤ v - m1 X - x)]
    · have h3 : (0 : ℝ) < 4 * (g - be * A) - (al + be - A) * (al + be - A) := by exact_mod_cast h3
      rw [of2 g, of1 al, of1 be, of1 A] at h3
      have h3 : 0 < 4 * (m2 g - m1 be * m1 A) - v * v := by rw [hv]; linarith
      linarith [sq_nonneg (2 * x - v)]
  have := aff e0 e1 hn hnx
  linarith

end DHK4.Cover.Cov
