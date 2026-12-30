module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_48_R

def r0 : Root := ⟨580000, 586000, 50000, 70000, 6115, 20000, (-34728), 34290, 417441⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-219)) 2
def cR1 : Cell := right k0 (mil (-219)) 2
def cL2 : Cell := left cL1 (mil 208720) 3
def cR2 : Cell := right cL1 (mil 208720) 3
def cL3 : Cell := left cL2 (mil (-17474)) 2
def cR3 : Cell := right cL2 (mil (-17474)) 2
def cL4 : Cell := left cR3 (mil 104360) 3
def cR4 : Cell := right cR3 (mil 104360) 3
def cL5 : Cell := left cR4 (mil (-8847)) 2
def cR5 : Cell := right cR4 (mil (-8847)) 2
def cL6 : Cell := left cR5 (mil 156540) 3
def cR6 : Cell := right cR5 (mil 156540) 3
def cL7 : Cell := left cL6 (mil 60000) 1
def cR7 : Cell := right cL6 (mil 60000) 1
def cL8 : Cell := left cR1 (mil 208720) 3
def cR8 : Cell := right cR1 (mil 208720) 3
def cL9 : Cell := left cL8 (mil 17035) 2
def cR9 : Cell := right cL8 (mil 17035) 2
def cL10 : Cell := left cL9 (mil 104360) 3
def cR10 : Cell := right cL9 (mil 104360) 3
def cL11 : Cell := left cR10 (mil 8408) 2
def cR11 : Cell := right cR10 (mil 8408) 2
def cL12 : Cell := left cL11 (mil 156540) 3
def cR12 : Cell := right cL11 (mil 156540) 3

end DHK4.Cover.Cov.B5_48_R
