module

public import DHK4.Profile.CheckInt

@[expose] public section

namespace DHK4.Profile
open Ck

/-! ## Joining chunks

The kernel keeps about 16 MB of cache per leaf inside one theorem. Large windows are therefore proved in
chunks, each by its own `decide +kernel`, and joined here without evaluating anything again. -/

namespace Ck
variable {m : Nat} {a b : Tree} {l h1 e E g G p0 p1 : Int}

theorem run_H (x : run a l (Int.ofNat m) e E g G p0 p1 = true) (y : run b (Int.ofNat m) h1 e E g G p0 p1 = true) :
    run (.H m a b) l h1 e E g G p0 p1 = true := by rw [run, x, y]; rfl
theorem run_E (x : run a l h1 e (Int.ofNat m) g G p0 p1 = true) (y : run b l h1 (Int.ofNat m) E g G p0 p1 = true) :
    run (.E m a b) l h1 e E g G p0 p1 = true := by rw [run, x, y]; rfl
theorem run_G (x : run a l h1 e E g (Int.ofNat m) p0 p1 = true) (y : run b l h1 e E (Int.ofNat m) G p0 p1 = true) :
    run (.G m a b) l h1 e E g G p0 p1 = true := by rw [run, x, y]; rfl
theorem run_P (x : run a l h1 e E g G p0 (Int.ofNat m) = true) (y : run b l h1 e E g G (Int.ofNat m) p1 = true) :
    run (.P m a b) l h1 e E g G p0 p1 = true := by rw [run, x, y]; rfl
end Ck

theorem check_join {l u e E g G p : Nat} {t : Tree}
    (x : rootOK (Int.ofNat l) (Int.ofNat u) (Int.ofNat e) (Int.ofNat E) (Int.ofNat g) (Int.ofNat G) (Int.ofNat p) = true)
    (y : run t (Int.ofNat l) (Int.ofNat u) (Int.ofNat e) (Int.ofNat E) (Int.ofNat g) (Int.ofNat G) 0
      (1000000 - Int.ofNat l) = true) : check ⟨l, u, e, E, g, G, p, t⟩ = true := by
  simp only [check, x, y, Bool.and_self]

end DHK4.Profile
