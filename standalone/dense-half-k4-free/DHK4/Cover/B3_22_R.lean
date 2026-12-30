module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_22_R

def r0 : Root := ⟨529750, 530187, 40625, 41250, 8125, 32000, (-23264), 36968, 779226⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 389613) 3
def cR1 : Cell := right k0 (mil 389613) 3

end DHK4.Cover.Cov.B3_22_R
