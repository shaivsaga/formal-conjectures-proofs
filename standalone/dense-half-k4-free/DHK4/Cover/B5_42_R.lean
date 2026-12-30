module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_42_R

def r0 : Root := ⟨580000, 586000, 30000, 50000, 6820, 27500, (-34728), 43585, 417441⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 4428) 2
def cR1 : Cell := right k0 (mil 4428) 2
def cL2 : Cell := left cL1 (mil 208720) 3
def cR2 : Cell := right cL1 (mil 208720) 3
def cL3 : Cell := left cL2 (mil (-15150)) 2
def cR3 : Cell := right cL2 (mil (-15150)) 2
def cL4 : Cell := left cR3 (mil 104360) 3
def cR4 : Cell := right cR3 (mil 104360) 3
def cL5 : Cell := left cR4 (mil (-5361)) 2
def cR5 : Cell := right cR4 (mil (-5361)) 2
def cL6 : Cell := left cR5 (mil 156540) 3
def cR6 : Cell := right cR5 (mil 156540) 3
def cL7 : Cell := left cR1 (mil 208720) 3
def cR7 : Cell := right cR1 (mil 208720) 3

end DHK4.Cover.Cov.B5_42_R
