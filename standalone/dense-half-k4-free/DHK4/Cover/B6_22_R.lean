module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_22_R

def r0 : Root := ⟨600000, 606000, 36000, 43000, 8163, 30500, (-39341), 39242, 379286⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-50)) 2
def cR1 : Cell := right k0 (mil (-50)) 2
def cL2 : Cell := left cL1 (mil 189643) 3
def cR2 : Cell := right cL1 (mil 189643) 3
def cL3 : Cell := left cL2 (mil (-19696)) 2
def cR3 : Cell := right cL2 (mil (-19696)) 2
def cL4 : Cell := left cR3 (mil 94821) 3
def cR4 : Cell := right cR3 (mil 94821) 3
def cL5 : Cell := left cR4 (mil (-9873)) 2
def cR5 : Cell := right cR4 (mil (-9873)) 2
def cL6 : Cell := left cR5 (mil 142232) 3
def cR6 : Cell := right cR5 (mil 142232) 3
def cL7 : Cell := left cR6 (mil (-4962)) 2
def cR7 : Cell := right cR6 (mil (-4962)) 2
def cL8 : Cell := left cR7 (mil 165937) 3
def cR8 : Cell := right cR7 (mil 165937) 3

end DHK4.Cover.Cov.B6_22_R
