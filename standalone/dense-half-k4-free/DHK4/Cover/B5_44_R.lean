module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_44_R

def r0 : Root := ⟨568000, 574000, 50000, 70000, 5995, 20000, (-32088), 34410, 452990⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 1161) 2
def cR1 : Cell := right k0 (mil 1161) 2
def cL2 : Cell := left cL1 (mil 226495) 3
def cR2 : Cell := right cL1 (mil 226495) 3
def cL3 : Cell := left cL2 (mil (-15464)) 2
def cR3 : Cell := right cL2 (mil (-15464)) 2
def cL4 : Cell := left cR3 (mil 113247) 3
def cR4 : Cell := right cR3 (mil 113247) 3
def cL5 : Cell := left cR4 (mil (-7152)) 2
def cR5 : Cell := right cR4 (mil (-7152)) 2
def cL6 : Cell := left cR5 (mil 169871) 3
def cR6 : Cell := right cR5 (mil 169871) 3

end DHK4.Cover.Cov.B5_44_R
