module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_36_R

def r0 : Root := ⟨528437, 528875, 41250, 41875, 8160, 32000, (-23020), 36620, 806613⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 403306) 3
def cR1 : Cell := right k0 (mil 403306) 3
def cL2 : Cell := left cL1 (mil 6800) 2
def cR2 : Cell := right cL1 (mil 6800) 2
def cL3 : Cell := left cR2 (mil 201653) 3
def cR3 : Cell := right cR2 (mil 201653) 3
def cL4 : Cell := left cR3 (mil 21710) 2
def cR4 : Cell := right cR3 (mil 21710) 2
def cL5 : Cell := left cR4 (mil 302479) 3
def cR5 : Cell := right cR4 (mil 302479) 3
def cL6 : Cell := left cR5 (mil 29165) 2
def cR6 : Cell := right cR5 (mil 29165) 2
def cL7 : Cell := left cR6 (mil 352892) 3
def cR7 : Cell := right cR6 (mil 352892) 3
def cL8 : Cell := left cR7 (mil 32892) 2
def cR8 : Cell := right cR7 (mil 32892) 2
def cL9 : Cell := left cR8 (mil 378099) 3
def cR9 : Cell := right cR8 (mil 378099) 3
def cL10 : Cell := left cR9 (mil 34756) 2
def cR10 : Cell := right cR9 (mil 34756) 2
def cL11 : Cell := left cR10 (mil 390702) 3
def cR11 : Cell := right cR10 (mil 390702) 3

end DHK4.Cover.Cov.B3_36_R
