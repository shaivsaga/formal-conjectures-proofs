module

public import BSharpCap.CapCertCheck

/-! Certificates in chunks: one kernel evaluation per subtree, joined by proof terms. No Mathlib. -/

@[expose] public section

namespace DenseHalfK4Free.Cap

/-- Some tree is accepted on this box. -/
def OkT (f : Fam) (md : Bool) (dl dh zl zh pl ph ql qh : Int) (s : Nat) : Prop :=
  ∃ t, chk f md t dl dh zl zh pl ph ql qh s = true

theorem and_ok {a b : Bool} (h : a = true) (h' : b = true) : (a && b) = true := by rw [h, h']; rfl

section
variable {f : Fam} {md : Bool} {dl dh zl zh pl ph ql qh : Int} {s : Nat}

theorem OkT.nd (m : Int) (hm : (dl + dh) / 2 = m) : OkT f md dl m zl zh pl ph ql qh s → OkT f md m dh zl zh pl ph ql qh s →
    OkT f md dl dh zl zh pl ph ql qh s := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.nd a b, by subst hm; exact and_ok ha hb⟩
theorem OkT.nz (m : Int) (hm : (zl + zh) / 2 = m) : OkT f md dl dh zl m pl ph ql qh s → OkT f md dl dh m zh pl ph ql qh s →
    OkT f md dl dh zl zh pl ph ql qh s := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.nz a b, by subst hm; exact and_ok ha hb⟩
theorem OkT.np (m : Int) (hm : (pl + ph) / 2 = m) : OkT f md dl dh zl zh pl m ql qh s → OkT f md dl dh zl zh m ph ql qh s →
    OkT f md dl dh zl zh pl ph ql qh s := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.np a b, by subst hm; exact and_ok ha hb⟩
theorem OkT.nq (m : Int) (hm : (ql + qh) / 2 = m) : OkT f md dl dh zl zh pl ph ql m s → OkT f md dl dh zl zh pl ph m qh s →
    OkT f md dl dh zl zh pl ph ql qh s := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.nq a b, by subst hm; exact and_ok ha hb⟩
theorem OkT.s2 (s' : Nat) (h : s2ok f (AF.v0 dl dh) (AF.v1 zl zh) s' = true) : OkT f md dl dh zl zh pl ph ql qh s' →
    OkT f md dl dh zl zh pl ph ql qh s := fun ⟨a, ha⟩ => ⟨.s2 s' a, and_ok h ha⟩

theorem checkB_of (h : f.ok = true) : OkT f true dl dh zl zh 0 1048576 0 1048576 0 →
    OkT f false dl dh zl zh 0 1048576 0 1048576 0 → ∃ a b, checkB f dl dh zl zh a b = true :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a, b, and_ok (and_ok h ha) hb⟩
end

/-- The same for the inner trees of Theorem C. -/
def OkI (f : Fam) (la dl dh zl zh sl sh al ah vl vh yl yh : Int) : Prop :=
  ∃ t, chkI f la t dl dh zl zh sl sh al ah vl vh yl yh = true
/-- The same for the outer trees. -/
def OkO (f : Fam) (dl dh zl zh sl sh : Int) : Prop := ∃ t, chkO f t dl dh zl zh sl sh = true

section
variable {f : Fam} {la dl dh zl zh sl sh al ah vl vh yl yh : Int}

theorem OkI.nd (m : Int) (hm : (dl + dh) / 2 = m) : OkI f la dl m zl zh sl sh al ah vl vh yl yh →
    OkI f la m dh zl zh sl sh al ah vl vh yl yh → OkI f la dl dh zl zh sl sh al ah vl vh yl yh :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.nd a b, by subst hm; exact and_ok ha hb⟩
theorem OkI.nz (m : Int) (hm : (zl + zh) / 2 = m) : OkI f la dl dh zl m sl sh al ah vl vh yl yh →
    OkI f la dl dh m zh sl sh al ah vl vh yl yh → OkI f la dl dh zl zh sl sh al ah vl vh yl yh :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.nz a b, by subst hm; exact and_ok ha hb⟩
theorem OkI.ns (m : Int) (hm : (sl + sh) / 2 = m) : OkI f la dl dh zl zh sl m al ah vl vh yl yh →
    OkI f la dl dh zl zh m sh al ah vl vh yl yh → OkI f la dl dh zl zh sl sh al ah vl vh yl yh :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.ns a b, by subst hm; exact and_ok ha hb⟩
theorem OkI.na (m : Int) (hm : (al + ah) / 2 = m) : OkI f la dl dh zl zh sl sh al m vl vh yl yh →
    OkI f la dl dh zl zh sl sh m ah vl vh yl yh → OkI f la dl dh zl zh sl sh al ah vl vh yl yh :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.na a b, by subst hm; exact and_ok ha hb⟩
theorem OkI.nv (m : Int) (hm : (vl + vh) / 2 = m) : OkI f la dl dh zl zh sl sh al ah vl m yl yh →
    OkI f la dl dh zl zh sl sh al ah m vh yl yh → OkI f la dl dh zl zh sl sh al ah vl vh yl yh :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.nv a b, by subst hm; exact and_ok ha hb⟩
theorem OkI.ny (m : Int) (hm : (yl + yh) / 2 = m) : OkI f la dl dh zl zh sl sh al ah vl vh yl m →
    OkI f la dl dh zl zh sl sh al ah vl vh m yh → OkI f la dl dh zl zh sl sh al ah vl vh yl yh :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.ny a b, by subst hm; exact and_ok ha hb⟩

theorem OkO.nd (m : Int) (hm : (dl + dh) / 2 = m) : OkO f dl m zl zh sl sh → OkO f m dh zl zh sl sh → OkO f dl dh zl zh sl sh :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.nd a b, by subst hm; exact and_ok ha hb⟩
theorem OkO.nz (m : Int) (hm : (zl + zh) / 2 = m) : OkO f dl dh zl m sl sh → OkO f dl dh m zh sl sh → OkO f dl dh zl zh sl sh :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.nz a b, by subst hm; exact and_ok ha hb⟩
theorem OkO.ns (m : Int) (hm : (sl + sh) / 2 = m) : OkO f dl dh zl zh sl m → OkO f dl dh zl zh m sh → OkO f dl dh zl zh sl sh :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.ns a b, by subst hm; exact and_ok ha hb⟩
theorem OkO.lam (y : Int) (hy : 1048576 - dl = y)
    (h : AF.pos (((AF.k (2 * la * T)).add (AF.sm 4 ((AF.v0 dl dh).mul (AF.v1 zl zh)))).sub (AF.k 1)) = true) :
    OkI f la dl dh zl zh sl sh 0 dh 0 dh 0 y → OkO f dl dh zl zh sl sh :=
  fun ⟨a, ha⟩ => ⟨.la la a, by subst hy; exact and_ok h ha⟩
end

end DenseHalfK4Free.Cap
