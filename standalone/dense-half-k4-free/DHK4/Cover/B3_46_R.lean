module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_46_R

def r0 : Root := ⟨528000, 529750, 50000, 52500, 7283, 26000, (-23182), 33122, 816307⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 408153) 3
def cR1 : Cell := right k0 (mil 408153) 3
def cL2 : Cell := left cL1 (mil 4970) 2
def cR2 : Cell := right cL1 (mil 4970) 2
def cL3 : Cell := left cR2 (mil 204076) 3
def cR3 : Cell := right cR2 (mil 204076) 3
def cL4 : Cell := left cR3 (mil 19046) 2
def cR4 : Cell := right cR3 (mil 19046) 2
def cL5 : Cell := left cR4 (mil 306114) 3
def cR5 : Cell := right cR4 (mil 306114) 3
def cL6 : Cell := left cR5 (mil 26084) 2
def cR6 : Cell := right cR5 (mil 26084) 2
def cL7 : Cell := left cR6 (mil 357133) 3
def cR7 : Cell := right cR6 (mil 357133) 3
def cL8 : Cell := left cR7 (mil 29603) 2
def cR8 : Cell := right cR7 (mil 29603) 2
def cL9 : Cell := left cR8 (mil 382643) 3
def cR9 : Cell := right cR8 (mil 382643) 3
def cL10 : Cell := left cR9 (mil 31362) 2
def cR10 : Cell := right cR9 (mil 31362) 2
def cL11 : Cell := left cR10 (mil 395398) 3
def cR11 : Cell := right cR10 (mil 395398) 3
def cL12 : Cell := left cR11 (mil 32242) 2
def cR12 : Cell := right cR11 (mil 32242) 2
def cL13 : Cell := left cR1 (mil 4970) 2
def cR13 : Cell := right cR1 (mil 4970) 2
def cL14 : Cell := left cR13 (mil 612230) 3
def cR14 : Cell := right cR13 (mil 612230) 3
def cL15 : Cell := left cL14 (mil 19046) 2
def cR15 : Cell := right cL14 (mil 19046) 2
def cL16 : Cell := left cR15 (mil 510191) 3
def cR16 : Cell := right cR15 (mil 510191) 3
def cL17 : Cell := left cL16 (mil 26084) 2
def cR17 : Cell := right cL16 (mil 26084) 2
def cL18 : Cell := left cR17 (mil 459172) 3
def cR18 : Cell := right cR17 (mil 459172) 3
def cL19 : Cell := left cL18 (mil 29603) 2
def cR19 : Cell := right cL18 (mil 29603) 2
def cL20 : Cell := left cR19 (mil 433662) 3
def cR20 : Cell := right cR19 (mil 433662) 3
def cL21 : Cell := left cL20 (mil 31362) 2
def cR21 : Cell := right cL20 (mil 31362) 2
def cL22 : Cell := left cR21 (mil 420907) 3
def cR22 : Cell := right cR21 (mil 420907) 3
def cL23 : Cell := left cL22 (mil 32242) 2
def cR23 : Cell := right cL22 (mil 32242) 2
def cL24 : Cell := left cR23 (mil 414530) 3
def cR24 : Cell := right cR23 (mil 414530) 3
def cL25 : Cell := left cL24 (mil 51250) 1
def cR25 : Cell := right cL24 (mil 51250) 1
def cL26 : Cell := left cR24 (mil 51250) 1
def cR26 : Cell := right cR24 (mil 51250) 1
def cL27 : Cell := left cL26 (mil 32682) 2
def cR27 : Cell := right cL26 (mil 32682) 2
def cL28 : Cell := left cR22 (mil 32242) 2
def cR28 : Cell := right cR22 (mil 32242) 2
def cL29 : Cell := left cR28 (mil 427284) 3
def cR29 : Cell := right cR28 (mil 427284) 3
def cL30 : Cell := left cL29 (mil 51250) 1
def cR30 : Cell := right cL29 (mil 51250) 1

end DHK4.Cover.Cov.B3_46_R
