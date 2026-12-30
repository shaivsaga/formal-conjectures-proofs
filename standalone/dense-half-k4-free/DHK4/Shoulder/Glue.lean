module

public import DHK4.Shoulder.Sound

/-! Checking a large certificate piece by piece. -/

@[expose] public section

namespace DHK4.Shoulder

theorem chk_se {m : ℤ} {l r : Cert} {C : Cell} (hl : check l { C with e1 := val m } = true)
    (hr : check r { C with e0 := val m } = true) : check (.se m l r) C = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk_sh {m : ℤ} {l r : Cert} {C : Cell} (hl : check l { C with h1 := val m } = true)
    (hr : check r { C with h0 := val m } = true) : check (.sh m l r) C = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk_sG {m : ℤ} {l r : Cert} {C : Cell} (hl : check l { C with G1 := val m } = true)
    (hr : check r { C with G0 := val m } = true) : check (.sG m l r) C = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

theorem chk_sw {m : ℤ} {l r : Cert} {C : Cell} (hl : check l { C with w1 := val m } = true)
    (hr : check r { C with w0 := val m } = true) : check (.sw m l r) C = true :=
  (Bool.and_eq_true _ _).mpr ⟨hl, hr⟩

end DHK4.Shoulder
