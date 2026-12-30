module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_38_R

def r0 : Root := ⟨574000, 580000, 30000, 50000, 6774, 27500, (-33396), 43631, 433612⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 5117) 2
def cR1 : Cell := right k0 (mil 5117) 2
def cL2 : Cell := left cL1 (mil 216806) 3
def cR2 : Cell := right cL1 (mil 216806) 3
def cL3 : Cell := left cL2 (mil (-14140)) 2
def cR3 : Cell := right cL2 (mil (-14140)) 2
def cL4 : Cell := left cR3 (mil 108403) 3
def cR4 : Cell := right cR3 (mil 108403) 3
def cL5 : Cell := left cR4 (mil (-4512)) 2
def cR5 : Cell := right cR4 (mil (-4512)) 2

end DHK4.Cover.Cov.B5_38_R
