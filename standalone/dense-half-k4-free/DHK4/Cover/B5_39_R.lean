module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_39_R

def r0 : Root := ⟨592000, 594000, 50000, 70000, 6242, 20000, (-36541), 34163, 392210⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-1189)) 2
def cR1 : Cell := right k0 (mil (-1189)) 2

end DHK4.Cover.Cov.B5_39_R
