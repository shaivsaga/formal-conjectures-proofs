module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_34_R

def r0 : Root := ⟨528875, 529750, 52500, 55000, 7059, 24500, (-23182), 32096, 797196⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 398598) 3
def cR1 : Cell := right k0 (mil 398598) 3
def cL2 : Cell := left cR1 (mil 4457) 2
def cR2 : Cell := right cR1 (mil 4457) 2
def cL3 : Cell := left cR2 (mil 597897) 3
def cR3 : Cell := right cR2 (mil 597897) 3
def cL4 : Cell := left cL3 (mil 18276) 2
def cR4 : Cell := right cL3 (mil 18276) 2
def cL5 : Cell := left cR4 (mil 498247) 3
def cR5 : Cell := right cR4 (mil 498247) 3
def cL6 : Cell := left cL5 (mil 25186) 2
def cR6 : Cell := right cL5 (mil 25186) 2
def cL7 : Cell := left cR6 (mil 448422) 3
def cR7 : Cell := right cR6 (mil 448422) 3
def cL8 : Cell := left cL7 (mil 28641) 2
def cR8 : Cell := right cL7 (mil 28641) 2
def cL9 : Cell := left cR8 (mil 423510) 3
def cR9 : Cell := right cR8 (mil 423510) 3

end DHK4.Cover.Cov.B3_34_R
