module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_40_R

def r0 : Root := ⟨528000, 531500, 55000, 60000, 6797, 23000, (-23510), 31108, 816307⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 408153) 3
def cR1 : Cell := right k0 (mil 408153) 3
def cL2 : Cell := left cR1 (mil 612230) 3
def cR2 : Cell := right cR1 (mil 612230) 3
def cL3 : Cell := left cL2 (mil 3799) 2
def cR3 : Cell := right cL2 (mil 3799) 2
def cL4 : Cell := left cR3 (mil 510191) 3
def cR4 : Cell := right cR3 (mil 510191) 3
def cL5 : Cell := left cL4 (mil 17453) 2
def cR5 : Cell := right cL4 (mil 17453) 2
def cL6 : Cell := left cR5 (mil 459172) 3
def cR6 : Cell := right cR5 (mil 459172) 3
def cL7 : Cell := left cL6 (mil 24280) 2
def cR7 : Cell := right cL6 (mil 24280) 2
def cL8 : Cell := left cR7 (mil 433662) 3
def cR8 : Cell := right cR7 (mil 433662) 3
def cL9 : Cell := left cL8 (mil 27694) 2
def cR9 : Cell := right cL8 (mil 27694) 2
def cL10 : Cell := left cR9 (mil 420907) 3
def cR10 : Cell := right cR9 (mil 420907) 3

end DHK4.Cover.Cov.B3_40_R
