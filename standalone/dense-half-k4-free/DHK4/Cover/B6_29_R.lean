module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_29_R

def r0 : Root := ⟨594000, 600000, 43000, 50000, 7486, 26000, (-37929), 36419, 388730⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-755)) 2
def cR1 : Cell := right k0 (mil (-755)) 2
def cL2 : Cell := left cL1 (mil 194365) 3
def cR2 : Cell := right cL1 (mil 194365) 3
def cL3 : Cell := left cL2 (mil (-19342)) 2
def cR3 : Cell := right cL2 (mil (-19342)) 2
def cL4 : Cell := left cR3 (mil 97182) 3
def cR4 : Cell := right cR3 (mil 97182) 3
def cL5 : Cell := left cR4 (mil (-10049)) 2
def cR5 : Cell := right cR4 (mil (-10049)) 2
def cL6 : Cell := left cR5 (mil 145773) 3
def cR6 : Cell := right cR5 (mil 145773) 3
def cL7 : Cell := left cR6 (mil (-5402)) 2
def cR7 : Cell := right cR6 (mil (-5402)) 2
def cL8 : Cell := left cR7 (mil 170069) 3
def cR8 : Cell := right cR7 (mil 170069) 3
def cL9 : Cell := left cR1 (mil 194365) 3
def cR9 : Cell := right cR1 (mil 194365) 3
def cL10 : Cell := left cL9 (mil 17832) 2
def cR10 : Cell := right cL9 (mil 17832) 2
def cL11 : Cell := left cL10 (mil 97182) 3
def cR11 : Cell := right cL10 (mil 97182) 3
def cL12 : Cell := left cR11 (mil 8538) 2
def cR12 : Cell := right cR11 (mil 8538) 2
def cL13 : Cell := left cL12 (mil 145773) 3
def cR13 : Cell := right cL12 (mil 145773) 3
def cL14 : Cell := left cR13 (mil 3891) 2
def cR14 : Cell := right cR13 (mil 3891) 2
def cL15 : Cell := left cL14 (mil 170069) 3
def cR15 : Cell := right cL14 (mil 170069) 3

end DHK4.Cover.Cov.B6_29_R
