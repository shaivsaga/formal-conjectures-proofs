module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_31_R

def r0 : Root := ⟨529750, 531500, 50000, 52500, 7301, 26000, (-23510), 33104, 779226⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 389613) 3
def cR1 : Cell := right k0 (mil 389613) 3
def cL2 : Cell := left cR1 (mil 4797) 2
def cR2 : Cell := right cR1 (mil 4797) 2
def cL3 : Cell := left cR2 (mil 584419) 3
def cR3 : Cell := right cR2 (mil 584419) 3
def cL4 : Cell := left cL3 (mil 18950) 2
def cR4 : Cell := right cL3 (mil 18950) 2
def cL5 : Cell := left cR4 (mil 487016) 3
def cR5 : Cell := right cR4 (mil 487016) 3
def cL6 : Cell := left cL5 (mil 26027) 2
def cR6 : Cell := right cL5 (mil 26027) 2
def cL7 : Cell := left cR6 (mil 438314) 3
def cR7 : Cell := right cR6 (mil 438314) 3
def cL8 : Cell := left cL7 (mil 29565) 2
def cR8 : Cell := right cL7 (mil 29565) 2
def cL9 : Cell := left cR8 (mil 413963) 3
def cR9 : Cell := right cR8 (mil 413963) 3

end DHK4.Cover.Cov.B3_31_R
