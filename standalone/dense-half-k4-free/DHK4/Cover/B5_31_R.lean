module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_31_R

def r0 : Root := ⟨562000, 568000, 30000, 50000, 6684, 27500, (-30804), 43721, 476505⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 6458) 2
def cR1 : Cell := right k0 (mil 6458) 2
def cL2 : Cell := left cR1 (mil 238252) 3
def cR2 : Cell := right cR1 (mil 238252) 3

end DHK4.Cover.Cov.B5_31_R
