module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_33_R

def r0 : Root := ⟨568000, 574000, 30000, 50000, 6728, 27500, (-32088), 43677, 452990⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 5794) 2
def cR1 : Cell := right k0 (mil 5794) 2

end DHK4.Cover.Cov.B5_33_R
