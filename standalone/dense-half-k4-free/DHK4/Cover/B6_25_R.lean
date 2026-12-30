module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_25_R

def r0 : Root := ⟨606000, 612000, 43000, 50000, 7637, 26000, (-40777), 36268, 371138⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-2255)) 2
def cR1 : Cell := right k0 (mil (-2255)) 2
def cL2 : Cell := left cR1 (mil 185569) 3
def cR2 : Cell := right cR1 (mil 185569) 3
def cL3 : Cell := left cL2 (mil 17006) 2
def cR3 : Cell := right cL2 (mil 17006) 2
def cL4 : Cell := left cL3 (mil 92784) 3
def cR4 : Cell := right cL3 (mil 92784) 3
def cL5 : Cell := left cR4 (mil 7375) 2
def cR5 : Cell := right cR4 (mil 7375) 2
def cL6 : Cell := left cL5 (mil 139176) 3
def cR6 : Cell := right cL5 (mil 139176) 3
def cL7 : Cell := left cR6 (mil 2560) 2
def cR7 : Cell := right cR6 (mil 2560) 2
def cL8 : Cell := left cL7 (mil 162372) 3
def cR8 : Cell := right cL7 (mil 162372) 3
def cL9 : Cell := left cR8 (mil 152) 2
def cR9 : Cell := right cR8 (mil 152) 2
def cL10 : Cell := left cL9 (mil 46500) 1
def cR10 : Cell := right cL9 (mil 46500) 1
def cL11 : Cell := left cR2 (mil 17006) 2
def cR11 : Cell := right cR2 (mil 17006) 2
def cL12 : Cell := left cR11 (mil 278353) 3
def cR12 : Cell := right cR11 (mil 278353) 3
def cL13 : Cell := left cL12 (mil 26637) 2
def cR13 : Cell := right cL12 (mil 26637) 2
def cL14 : Cell := left cR13 (mil 231961) 3
def cR14 : Cell := right cR13 (mil 231961) 3

end DHK4.Cover.Cov.B6_25_R
