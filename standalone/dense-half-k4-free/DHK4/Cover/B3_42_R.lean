module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_42_R

def r0 : Root := ⟨531500, 533250, 40000, 42500, 7733, 30500, (-23839), 37672, 746329⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 373164) 3
def cR1 : Cell := right k0 (mil 373164) 3
def cL2 : Cell := left cL1 (mil 6916) 2
def cR2 : Cell := right cL1 (mil 6916) 2
def cL3 : Cell := left cR2 (mil 186582) 3
def cR3 : Cell := right cR2 (mil 186582) 3
def cL4 : Cell := left cR3 (mil 22294) 2
def cR4 : Cell := right cR3 (mil 22294) 2
def cL5 : Cell := left cR4 (mil 279873) 3
def cR5 : Cell := right cR4 (mil 279873) 3
def cL6 : Cell := left cR5 (mil 29983) 2
def cR6 : Cell := right cR5 (mil 29983) 2
def cL7 : Cell := left cR6 (mil 326518) 3
def cR7 : Cell := right cR6 (mil 326518) 3
def cL8 : Cell := left cR1 (mil 6916) 2
def cR8 : Cell := right cR1 (mil 6916) 2
def cL9 : Cell := left cR8 (mil 559746) 3
def cR9 : Cell := right cR8 (mil 559746) 3
def cL10 : Cell := left cL9 (mil 22294) 2
def cR10 : Cell := right cL9 (mil 22294) 2
def cL11 : Cell := left cR10 (mil 466455) 3
def cR11 : Cell := right cR10 (mil 466455) 3
def cL12 : Cell := left cL11 (mil 29983) 2
def cR12 : Cell := right cL11 (mil 29983) 2
def cL13 : Cell := left cR12 (mil 419809) 3
def cR13 : Cell := right cR12 (mil 419809) 3
def cL14 : Cell := left cL13 (mil 33827) 2
def cR14 : Cell := right cL13 (mil 33827) 2
def cL15 : Cell := left cR14 (mil 396486) 3
def cR15 : Cell := right cR14 (mil 396486) 3
def cL16 : Cell := left cL15 (mil 35749) 2
def cR16 : Cell := right cL15 (mil 35749) 2
def cL17 : Cell := left cR16 (mil 384825) 3
def cR17 : Cell := right cR16 (mil 384825) 3

end DHK4.Cover.Cov.B3_42_R
