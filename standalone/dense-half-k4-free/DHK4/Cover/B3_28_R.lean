module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_28_R

def r0 : Root := ⟨528000, 528875, 42500, 43750, 7885, 30500, (-23020), 36270, 816307⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 408153) 3
def cR1 : Cell := right k0 (mil 408153) 3

end DHK4.Cover.Cov.B3_28_R
