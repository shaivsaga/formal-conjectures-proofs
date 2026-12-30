module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_23_R

def r0 : Root := ⟨612000, 620000, 36000, 43000, 8315, 30500, (-42729), 39090, 364077⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-1820)) 2
def cR1 : Cell := right k0 (mil (-1820)) 2
def cL2 : Cell := left cL1 (mil 182038) 3
def cR2 : Cell := right cL1 (mil 182038) 3
def cL3 : Cell := left cL2 (mil (-22275)) 2
def cR3 : Cell := right cL2 (mil (-22275)) 2
def cL4 : Cell := left cR3 (mil 91019) 3
def cR4 : Cell := right cR3 (mil 91019) 3
def cL5 : Cell := left cR4 (mil (-12048)) 2
def cR5 : Cell := right cR4 (mil (-12048)) 2
def cL6 : Cell := left cR5 (mil 136528) 3
def cR6 : Cell := right cR5 (mil 136528) 3
def cL7 : Cell := left cR6 (mil (-6934)) 2
def cR7 : Cell := right cR6 (mil (-6934)) 2
def cL8 : Cell := left cR1 (mil 182038) 3
def cR8 : Cell := right cR1 (mil 182038) 3
def cL9 : Cell := left cR8 (mil 18635) 2
def cR9 : Cell := right cR8 (mil 18635) 2
def cL10 : Cell := left cR9 (mil 273057) 3
def cR10 : Cell := right cR9 (mil 273057) 3
def cL11 : Cell := left cL10 (mil 28862) 2
def cR11 : Cell := right cL10 (mil 28862) 2
def cL12 : Cell := left cR11 (mil 227547) 3
def cR12 : Cell := right cR11 (mil 227547) 3
def cL13 : Cell := left cL12 (mil 33976) 2
def cR13 : Cell := right cL12 (mil 33976) 2
def cL14 : Cell := left cR13 (mil 204792) 3
def cR14 : Cell := right cR13 (mil 204792) 3

end DHK4.Cover.Cov.B6_23_R
