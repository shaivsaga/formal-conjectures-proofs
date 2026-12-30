module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_27_R

def r0 : Root := ⟨612000, 620000, 43000, 50000, 7717, 26000, (-42729), 36188, 364077⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-3271)) 2
def cR1 : Cell := right k0 (mil (-3271)) 2
def cL2 : Cell := left cR1 (mil 182038) 3
def cR2 : Cell := right cR1 (mil 182038) 3
def cL3 : Cell := left cR2 (mil 16458) 2
def cR3 : Cell := right cR2 (mil 16458) 2
def cL4 : Cell := left cL3 (mil 273057) 3
def cR4 : Cell := right cL3 (mil 273057) 3
def cL5 : Cell := left cL4 (mil 6593) 2
def cR5 : Cell := right cL4 (mil 6593) 2
def cL6 : Cell := left cL5 (mil 227547) 3
def cR6 : Cell := right cL5 (mil 227547) 3
def cL7 : Cell := left cL6 (mil 1661) 2
def cR7 : Cell := right cL6 (mil 1661) 2
def cL8 : Cell := left cL7 (mil 204792) 3
def cR8 : Cell := right cL7 (mil 204792) 3
def cL9 : Cell := left cL8 (mil (-805)) 2
def cR9 : Cell := right cL8 (mil (-805)) 2
def cL10 : Cell := left cL9 (mil 46500) 1
def cR10 : Cell := right cL9 (mil 46500) 1
def cL11 : Cell := left cR3 (mil 273057) 3
def cR11 : Cell := right cR3 (mil 273057) 3
def cL12 : Cell := left cL11 (mil 26323) 2
def cR12 : Cell := right cL11 (mil 26323) 2
def cL13 : Cell := left cR12 (mil 227547) 3
def cR13 : Cell := right cR12 (mil 227547) 3
def cL14 : Cell := left cL13 (mil 31255) 2
def cR14 : Cell := right cL13 (mil 31255) 2
def cL15 : Cell := left cR14 (mil 204792) 3
def cR15 : Cell := right cR14 (mil 204792) 3
def cL16 : Cell := left cR15 (mil 33721) 2
def cR16 : Cell := right cR15 (mil 33721) 2

end DHK4.Cover.Cov.B6_27_R
