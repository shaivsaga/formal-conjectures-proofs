module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_45_R

def r0 : Root := ⟨528000, 528437, 52500, 53750, 7049, 24500, (-22938), 32106, 816307⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 408153) 3
def cR1 : Cell := right k0 (mil 408153) 3
def cL2 : Cell := left cR1 (mil 612230) 3
def cR2 : Cell := right cR1 (mil 612230) 3
def cL3 : Cell := left cL2 (mil 4584) 2
def cR3 : Cell := right cL2 (mil 4584) 2
def cL4 : Cell := left cR3 (mil 510191) 3
def cR4 : Cell := right cR3 (mil 510191) 3
def cL5 : Cell := left cL4 (mil 18345) 2
def cR5 : Cell := right cL4 (mil 18345) 2
def cL6 : Cell := left cR5 (mil 459172) 3
def cR6 : Cell := right cR5 (mil 459172) 3
def cL7 : Cell := left cL6 (mil 25225) 2
def cR7 : Cell := right cL6 (mil 25225) 2
def cL8 : Cell := left cR7 (mil 433662) 3
def cR8 : Cell := right cR7 (mil 433662) 3
def cL9 : Cell := left cL8 (mil 28665) 2
def cR9 : Cell := right cL8 (mil 28665) 2
def cL10 : Cell := left cR9 (mil 420907) 3
def cR10 : Cell := right cR9 (mil 420907) 3
def cL11 : Cell := left cL10 (mil 30385) 2
def cR11 : Cell := right cL10 (mil 30385) 2
def cL12 : Cell := left cR11 (mil 414530) 3
def cR12 : Cell := right cR11 (mil 414530) 3
def cL13 : Cell := left cR12 (mil 31245) 2
def cR13 : Cell := right cR12 (mil 31245) 2
def cL14 : Cell := left cR13 (mil 417718) 3
def cR14 : Cell := right cR13 (mil 417718) 3
def cL15 : Cell := left cR10 (mil 30385) 2
def cR15 : Cell := right cR10 (mil 30385) 2
def cL16 : Cell := left cR15 (mil 427284) 3
def cR16 : Cell := right cR15 (mil 427284) 3
def cL17 : Cell := left cL16 (mil 31245) 2
def cR17 : Cell := right cL16 (mil 31245) 2
def cL18 : Cell := left cR17 (mil 424095) 3
def cR18 : Cell := right cR17 (mil 424095) 3
def cL19 : Cell := left cL18 (mil 31675) 2
def cR19 : Cell := right cL18 (mil 31675) 2
def cL20 : Cell := left cR19 (mil 53125) 1
def cR20 : Cell := right cR19 (mil 53125) 1
def cL21 : Cell := left cL20 (mil 422501) 3
def cR21 : Cell := right cL20 (mil 422501) 3
def cL22 : Cell := left cR18 (mil 31675) 2
def cR22 : Cell := right cR18 (mil 31675) 2

end DHK4.Cover.Cov.B3_45_R
