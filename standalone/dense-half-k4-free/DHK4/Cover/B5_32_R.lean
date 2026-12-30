module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_32_R

def r0 : Root := ⟨554000, 560000, 50000, 70000, 5864, 20000, (-29129), 34541, 516678⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 258339) 3
def cR1 : Cell := right k0 (mil 258339) 3

end DHK4.Cover.Cov.B5_32_R
