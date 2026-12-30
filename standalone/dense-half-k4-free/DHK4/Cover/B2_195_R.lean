module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B2_195_R

def r0 : Root := ⟨526500, 527000, 56500, 59750, 6886, 23000, (-22672), 30269, 852051⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 426025) 3
def cR1 : Cell := right k0 (mil 426025) 3

end DHK4.Cover.Cov.B2_195_R
