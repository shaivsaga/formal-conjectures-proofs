module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_37_R

def r0 : Root := ⟨531500, 535000, 45000, 50000, 7349, 27500, (-24171), 35556, 746329⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 373164) 3
def cR1 : Cell := right k0 (mil 373164) 3

end DHK4.Cover.Cov.B3_37_R
