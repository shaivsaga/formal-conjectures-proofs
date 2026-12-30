module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_46_R

def r0 : Root := ⟨574000, 580000, 50000, 70000, 6054, 20000, (-33396), 34351, 433612⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 477) 2
def cR1 : Cell := right k0 (mil 477) 2
def cL2 : Cell := left cL1 (mil 216806) 3
def cR2 : Cell := right cL1 (mil 216806) 3
def cL3 : Cell := left cL2 (mil (-16460)) 2
def cR3 : Cell := right cL2 (mil (-16460)) 2
def cL4 : Cell := left cR3 (mil 108403) 3
def cR4 : Cell := right cR3 (mil 108403) 3
def cL5 : Cell := left cR4 (mil (-7992)) 2
def cR5 : Cell := right cR4 (mil (-7992)) 2
def cL6 : Cell := left cR5 (mil 162604) 3
def cR6 : Cell := right cR5 (mil 162604) 3
def cL7 : Cell := left cL6 (mil 60000) 1
def cR7 : Cell := right cL6 (mil 60000) 1

end DHK4.Cover.Cov.B5_46_R
