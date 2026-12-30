module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_28_R

def r0 : Root := ⟨600000, 606000, 50000, 70000, 6331, 20000, (-39341), 34074, 379286⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-2634)) 2
def cR1 : Cell := right k0 (mil (-2634)) 2
def cL2 : Cell := left cR1 (mil 189643) 3
def cR2 : Cell := right cR1 (mil 189643) 3
def cL3 : Cell := left cL2 (mil 15720) 2
def cR3 : Cell := right cL2 (mil 15720) 2
def cL4 : Cell := left cL3 (mil 94821) 3
def cR4 : Cell := right cL3 (mil 94821) 3
def cL5 : Cell := left cR4 (mil 6543) 2
def cR5 : Cell := right cR4 (mil 6543) 2
def cL6 : Cell := left cL5 (mil 142232) 3
def cR6 : Cell := right cL5 (mil 142232) 3
def cL7 : Cell := left cR6 (mil 1954) 2
def cR7 : Cell := right cR6 (mil 1954) 2
def cL8 : Cell := left cL7 (mil 60000) 1
def cR8 : Cell := right cL7 (mil 60000) 1
def cL9 : Cell := left cL8 (mil 165937) 3
def cR9 : Cell := right cL8 (mil 165937) 3
def cL10 : Cell := left cR9 (mil (-340)) 2
def cR10 : Cell := right cR9 (mil (-340)) 2
def cL11 : Cell := left cL10 (mil 55000) 1
def cR11 : Cell := right cL10 (mil 55000) 1
def cL12 : Cell := left cR2 (mil 15720) 2
def cR12 : Cell := right cR2 (mil 15720) 2
def cL13 : Cell := left cL12 (mil 284464) 3
def cR13 : Cell := right cL12 (mil 284464) 3
def cL14 : Cell := left cL13 (mil 6543) 2
def cR14 : Cell := right cL13 (mil 6543) 2
def cL15 : Cell := left cL14 (mil 237053) 3
def cR15 : Cell := right cL14 (mil 237053) 3
def cL16 : Cell := left cL15 (mil 1954) 2
def cR16 : Cell := right cL15 (mil 1954) 2
def cL17 : Cell := left cL16 (mil 60000) 1
def cR17 : Cell := right cL16 (mil 60000) 1

end DHK4.Cover.Cov.B6_28_R
