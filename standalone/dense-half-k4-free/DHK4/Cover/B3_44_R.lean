module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_44_R

def r0 : Root := ⟨535000, 542000, 40000, 50000, 7037, 27500, (-25517), 38368, 690579⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 345289) 3
def cR1 : Cell := right k0 (mil 345289) 3
def cL2 : Cell := left cL1 (mil 6425) 2
def cR2 : Cell := right cL1 (mil 6425) 2
def cL3 : Cell := left cR2 (mil 172644) 3
def cR3 : Cell := right cR2 (mil 172644) 3
def cL4 : Cell := left cR1 (mil 6425) 2
def cR4 : Cell := right cR1 (mil 6425) 2
def cL5 : Cell := left cR4 (mil 517934) 3
def cR5 : Cell := right cR4 (mil 517934) 3
def cL6 : Cell := left cL5 (mil 22396) 2
def cR6 : Cell := right cL5 (mil 22396) 2
def cL7 : Cell := left cR6 (mil 431611) 3
def cR7 : Cell := right cR6 (mil 431611) 3
def cL8 : Cell := left cL7 (mil 30382) 2
def cR8 : Cell := right cL7 (mil 30382) 2
def cL9 : Cell := left cR8 (mil 388450) 3
def cR9 : Cell := right cR8 (mil 388450) 3
def cL10 : Cell := left cL9 (mil 34375) 2
def cR10 : Cell := right cL9 (mil 34375) 2

end DHK4.Cover.Cov.B3_44_R
