module

public import H0Region.CellReal3
public import H0Region.CellTree
public import H0Region.Build

/-! # Soundness of the executable checker on real weighted K4-free graphs -/

@[expose] public section

namespace DenseHalfK4Free.H0R.Cell

/-- Value of a dyadic number. -/
noncomputable def val (a : Dy) : ℝ := a.n / 2 ^ a.e

theorem sh_eq (n : ℤ) (k : ℕ) : Dy.sh n k = n * 2 ^ k := by
  cases n with
  | ofNat m => change ((m * 2 ^ k : ℕ) : ℤ) = (m : ℤ) * 2 ^ k; push_cast; rfl
  | negSucc m =>
    have hpos : 0 < (m + 1) * 2 ^ k := by positivity
    change Int.negSucc (Nat.pred ((m + 1) * 2 ^ k)) = _
    rw [Int.negSucc_eq, Int.negSucc_eq]
    have : ((Nat.pred ((m + 1) * 2 ^ k) : ℕ) : ℤ) + 1 = ((m : ℤ) + 1) * 2 ^ k := by
      have h : Nat.pred ((m + 1) * 2 ^ k) + 1 = (m + 1) * 2 ^ k := Nat.succ_pred_eq_of_pos hpos
      exact_mod_cast h
    rw [this]; ring
theorem leI_iff (a b : ℤ) : Dy.leI a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp only [Dy.leI, Nat.ble_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, Bool.false_eq_true, false_iff, true_iff] <;> omega

theorem val_add (a b : Dy) : val (a + b) = val a + val b := by
  obtain ⟨n, e⟩ := a; obtain ⟨m, f⟩ := b
  change val (match Nat.ble e f with
    | true => ⟨Dy.sh n (f - e) + m, f⟩
    | false => ⟨n + Dy.sh m (e - f), e⟩) = _
  rcases hb : Nat.ble e f with _ | _
  · have h' : f ≤ e := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega : e ≤ f)] at hb; exact absurd hb (by decide)
    have e1 : (2:ℝ) ^ e = 2 ^ f * 2 ^ (e - f) := by rw [← pow_add]; congr 1; omega
    simp only [val, sh_eq]; push_cast; rw [e1]; field_simp
  · have h' : e ≤ f := Nat.le_of_ble_eq_true hb
    have e1 : (2:ℝ) ^ f = 2 ^ e * 2 ^ (f - e) := by rw [← pow_add]; congr 1; omega
    simp only [val, sh_eq]; push_cast; rw [e1]; field_simp
theorem val_neg (a : Dy) : val (Dy.neg a) = -val a := by
  obtain ⟨n, e⟩ := a; change ((-n : ℤ) : ℝ) / 2 ^ e = -((n : ℝ) / 2 ^ e); push_cast; ring
theorem val_sub (a b : Dy) : val (a - b) = val a - val b := by
  have := val_add a (Dy.neg b)
  change val (Dy.add a (Dy.neg b)) = _ at this
  change val (Dy.add a (Dy.neg b)) = _
  rw [this, val_neg]; ring
theorem val_mul (a b : Dy) : val (a * b) = val a * val b := by
  obtain ⟨n, e⟩ := a; obtain ⟨m, f⟩ := b
  change ((n * m : ℤ) : ℝ) / 2 ^ (e + f) = (n : ℝ) / 2 ^ e * ((m : ℝ) / 2 ^ f)
  push_cast; rw [pow_add]; field_simp
theorem val_nat (n : ℕ) : val ((n : ℕ) : Dy) = ((n : ℕ) : ℝ) := by change val ⟨n, 0⟩ = _; unfold val; simp
theorem ble_iff (a b : Dy) : Dy.ble a b = true ↔ val a ≤ val b := by
  obtain ⟨n, e⟩ := a; obtain ⟨m, f⟩ := b
  change Dy.leI (Dy.sh n f) (Dy.sh m e) = true ↔ (n : ℝ) / 2 ^ e ≤ (m : ℝ) / 2 ^ f
  rw [leI_iff, sh_eq, sh_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl
theorem ble_false {a b : Dy} (h : Dy.ble a b = false) : val b ≤ val a := by
  by_contra hc
  rw [(ble_iff a b).mpr (le_of_lt (not_le.mp hc))] at h; exact absurd h (by decide)
theorem val_min (a b : Dy) : val (min a b) = min (val a) (val b) := by
  change val (match Dy.ble a b with | true => a | false => b) = _
  rcases h : Dy.ble a b with _ | _
  · exact (min_eq_right (ble_false h)).symm
  · exact (min_eq_left ((ble_iff a b).mp h)).symm
theorem val_max (a b : Dy) : val (max a b) = max (val a) (val b) := by
  change val (match Dy.ble a b with | true => b | false => a) = _
  rcases h : Dy.ble a b with _ | _
  · exact (max_eq_left (ble_false h)).symm
  · exact (max_eq_right ((ble_iff a b).mp h)).symm

noncomputable def Fm.toR : Fm Dy → Fm ℝ
  | .le a b => .le (val a) (val b)
  | .lt a b => .lt (val a) (val b)
  | .and p q => .and p.toR q.toR
  | .or p q => .or p.toR q.toR

theorem chk_holds : ∀ f : Fm Dy, f.chk = true → f.toR.holds
  | .le a b, h => (ble_iff a b).mp h
  | .lt a b, h => by
    change (match Dy.ble b a with | true => false | false => true) = true at h
    rcases hb : Dy.ble b a with _ | _
    · exact not_le.mp fun h' => by rw [(ble_iff b a).mpr h'] at hb; exact absurd hb (by decide)
    · rw [hb] at h; exact (Bool.false_ne_true h).elim
  | .and p q, h => by
    change (match p.chk with | true => q.chk | false => false) = true at h
    rcases hp : p.chk with _ | _
    · rw [hp] at h; exact (Bool.false_ne_true h).elim
    · rw [hp] at h; exact ⟨chk_holds p hp, chk_holds q h⟩
  | .or p q, h => by
    change (match p.chk with | true => true | false => q.chk) = true at h
    rcases hp : p.chk with _ | _
    · rw [hp] at h; exact Or.inr (chk_holds q h)
    · exact Or.inl (chk_holds p hp)

noncomputable def Con.toR (K : Con Dy) : Con ℝ := ⟨val K.cL, val K.cH, val K.FL, val K.FH, val K.hf⟩
noncomputable def Row.toR (r : Row Dy) : Row ℝ := ⟨val r.A0, val r.A1, val r.dl, val r.u, val r.qa, val r.qb⟩
noncomputable def Box.toR (c : Box Dy) : Box ℝ :=
  ⟨val c.h0, val c.h1, val c.j0, val c.j1, val c.d0, val c.d1, val c.b0, val c.b1, val c.g0, val c.g1⟩
noncomputable def Par.toR (p : Par Dy) : Par ℝ where
  v0m := val p.v0m
  ml := val p.ml
  nl := val p.nl
  DH := val p.DH
  Db := val p.Db
  Eb0 := val p.Eb0
  Eb := val p.Eb
  g := val p.g
  DJl := val p.DJl
  DJh := val p.DJh
  phi := val p.phi
  psi := val p.psi
  l := val p.l
  eS := val p.eS
  eB := val p.eB
  eJ := val p.eJ
  rho := val p.rho
  ns := val p.ns
  vr0 := val p.vr0
  vr1 := val p.vr1
  eL := val p.eL
  eH := val p.eH
  df := val p.df
  el0 := val p.el0
  elo := val p.elo
  cp := val p.cp
  hp := val p.hp
  lS := val p.lS
  lB := val p.lB
  lJ := val p.lJ
  gS := val p.gS
  gB := val p.gB
  gJ := val p.gJ
  piS := val p.piS
  piB := val p.piB
  piJ := val p.piJ
  P := val p.P
  pb := val p.pb
  dlo := val p.dlo
  Ds := val p.Ds
  al := val p.al
  ka := val p.ka
  nu := val p.nu
  w := val p.w
  w0 := val p.w0
  om := val p.om
  rB := val p.rB
  rJ := val p.rJ
  s0 := val p.s0
  s1 := val p.s1
  m := val p.m
  eh := val p.eh
  Slo := val p.Slo
  Shi := val p.Shi
  eh2 := val p.eh2
  bn := val p.bn
  bw := val p.bw
  x := val p.x
  mu1 := val p.mu1
  mu2 := val p.mu2

section
variable (K : Con Dy) (r : Row Dy) (c : Box Dy) (p : Par Dy) (T : ℕ)
theorem fm1_toR : (fm1 K r c p).toR = fm1 K.toR r.toR c.toR p.toR := by
  simp only [fm1, Fm.toR, val_add, val_sub, val_mul, val_nat]; rfl
theorem fm2_toR : (fm2 K r c p).toR = fm2 K.toR r.toR c.toR p.toR := by
  simp only [fm2, Fm.toR, val_add, val_sub, val_mul, val_nat]; rfl
theorem fm3_toR : (fm3 K r c p).toR = fm3 K.toR r.toR c.toR p.toR := by
  simp only [fm3, tz, Fm.toR, val_add, val_sub, val_mul, val_nat]; rfl
theorem fm4_toR : (fm4 K r c T p).toR = fm4 K.toR r.toR c.toR T p.toR := by
  simp only [fm4, Fm.toR, val_add, val_sub, val_mul, val_nat]; rfl
theorem fm5_toR : (fm5 K c T p).toR = fm5 K.toR c.toR T p.toR := by
  simp only [fm5, slL, slU, Fm.toR, val_add, val_sub, val_mul, val_nat]; rfl
theorem fm6_toR : (fm6 r c p).toR = fm6 r.toR c.toR p.toR := by
  simp only [fm6, fin, Fm.toR, val_add, val_sub, val_mul, val_nat, val_min]; rfl
theorem fmE_toR : (fmE r c).toR = fmE r.toR c.toR := by
  simp only [fmE, Fm.toR, val_add, val_mul, val_nat]; rfl
end

theorem con_ok : ConOK con.toR := by
  constructor <;> simp only [Con.toR, con, val] <;> norm_num

/-! ## The one-variable bound -/

/-- Value of a dyadic polynomial. -/
noncomputable def ev (s : ℝ) : List Dy → ℝ
  | [] => 0
  | b :: p => val b + s * ev s p

theorem ev_zipAdd (s : ℝ) : ∀ p q : List Dy, ev s (zipAdd p q) = ev s p + ev s q
  | [], q => by simp [zipAdd, ev]
  | a :: p, [] => by simp [zipAdd, ev]
  | a :: p, b :: q => by simp only [zipAdd, ev, ev_zipAdd s p q, val_add]; ring
theorem ev_map (s : ℝ) (a : Dy) : ∀ q : List Dy, ev s (q.map (a * ·)) = val a * ev s q
  | [] => by simp [ev]
  | b :: q => by simp only [List.map_cons, ev, ev_map s a q, val_mul]; ring
theorem ev_shift (s : ℝ) (a : Dy) : ∀ p : List Dy, ev s (shift a p) = ev (val a + s) p
  | [] => by simp [shift, ev]
  | b :: p => by
    simp only [shift, ev_zipAdd, ev_map, ev, ev_shift s a p, val_nat]; push_cast; ring
theorem lowP_le {w : Dy} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ val w) :
    ∀ p : List Dy, val (lowP w p) ≤ 0 ∧ val (lowP w p) ≤ ev s p
  | [] => by
    change val ((0:ℕ) : Dy) ≤ 0 ∧ val ((0:ℕ) : Dy) ≤ 0
    rw [val_nat]; simp
  | b :: p => by
    obtain ⟨i1, i2⟩ := lowP_le h0 h1 p
    simp only [lowP, ev, val_add, val_mul, val_min, val_nat]
    push_cast
    have a1 : val w * val (lowP w p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (h0.trans h1) i1
    have a2 : min (val b) 0 ≤ 0 := min_le_right _ _
    have a3 : min (val b) 0 ≤ val b := min_le_left _ _
    have a4 := mul_le_mul_of_nonpos_right h1 i1
    have a5 := mul_le_mul_of_nonneg_left i2 h0
    exact ⟨by linarith, by linarith⟩

theorem xOK_sound {T : ℕ} {h0 h1 x : Dy} (hx : xOK T h0 h1 x = true) (hh : 1 / 2 < val h0) (h34 : 4 * val h1 ≤ 3) :
    0 < T ∧ T ≤ 23 ∧ ∀ h, val h0 ≤ h → h ≤ val h1 → val x ≤ Xf (T / 23) h (eo h) := by
  unfold xOK at hx
  split_ifs at hx with h7
  · have hT : T = 7 := Nat.eq_of_beq_eq_true h7
    subst hT
    simp only [Bool.and_eq_true, ble_iff, val_mul, val_nat] at hx
    push_cast at hx
    refine ⟨by norm_num, by norm_num, fun h a b => ?_⟩
    have := lemmaX (h := h) (by linarith) (by linarith [hx.2])
    push_cast; linarith [hx.1]
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at hx
    obtain ⟨hT, hx⟩ := hx
    have key : ∀ h, val h0 ≤ h → h ≤ val h1 → 0 ≤ ev h (zipAdd ((polyX T).map fun n => ⟨n, 0⟩)
        [((0:ℕ):Dy) - ((scX T : ℕ) : Dy) * x, ((2:ℕ):Dy) * ((scX T : ℕ) : Dy) * x, ((0:ℕ):Dy) - ((scX T : ℕ) : Dy) * x]) := by
      intro h a b
      have e := ev_shift (h - val h0) h0 (zipAdd ((polyX T).map fun n => ⟨n, 0⟩)
        [((0:ℕ):Dy) - ((scX T : ℕ) : Dy) * x, ((2:ℕ):Dy) * ((scX T : ℕ) : Dy) * x, ((0:ℕ):Dy) - ((scX T : ℕ) : Dy) * x])
      rw [show val h0 + (h - val h0) = h by ring] at e
      rw [← e]
      split at hx
      · exact absurd hx (by decide)
      · rename_i b' p' heq
        rw [heq]
        rw [ble_iff, val_nat, val_add, val_mul, val_sub] at hx
        push_cast at hx
        have hs0 : 0 ≤ h - val h0 := by linarith
        have hs1 : h - val h0 ≤ val (h1 - h0) := by rw [val_sub]; linarith
        obtain ⟨i1, i2⟩ := lowP_le hs0 hs1 p'
        rw [val_sub] at hs1
        have a4 := mul_le_mul_of_nonpos_right hs1 i1
        have a5 := mul_le_mul_of_nonneg_left i2 hs0
        change 0 ≤ val b' + (h - val h0) * ev (h - val h0) p'
        linarith
    rcases hT with hT | hT
    all_goals
      have hT' := Nat.eq_of_beq_eq_true hT
      subst hT'
      refine ⟨by norm_num, by norm_num, fun h a b => ?_⟩
      have hk := key h a b
      have ht : 0 < 1 - h := by linarith
      rw [ev_zipAdd] at hk
      simp only [polyX, scX, List.map_cons, List.map_nil, ev, val_sub, val_mul, val_nat] at hk
      simp only [val] at hk ⊢
      push_cast at hk ⊢
      set X := (x.n : ℝ) / 2 ^ x.e
      unfold Xf eo
      rw [← sub_nonneg]
      have hu : 0 < (1 - h) ^ 2 := by positivity
      first
        | (refine nonneg_of_mul_nonneg_right (a := (1 - h) ^ 2 * 788818286727000) ?_ (by positivity)
           refine hk.trans_eq ?_
           field_simp
           ring1)
        | (refine nonneg_of_mul_nonneg_right (a := (1 - h) ^ 2 * 68592894498) ?_ (by positivity)
           refine hk.trans_eq ?_
           field_simp
           ring1)

end DenseHalfK4Free.H0R.Cell
