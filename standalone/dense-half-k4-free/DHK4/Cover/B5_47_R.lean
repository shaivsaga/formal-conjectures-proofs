module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_47_R

def r0 : Root := ⟨586000, 592000, 50000, 70000, 6177, 20000, (-36084), 34228, 403806⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-928)) 2
def cR1 : Cell := right k0 (mil (-928)) 2
def cL2 : Cell := left cL1 (mil 201903) 3
def cR2 : Cell := right cL1 (mil 201903) 3
def cL3 : Cell := left cL2 (mil (-18506)) 2
def cR3 : Cell := right cL2 (mil (-18506)) 2
def cL4 : Cell := left cR3 (mil 100951) 3
def cR4 : Cell := right cR3 (mil 100951) 3
def cL5 : Cell := left cR4 (mil (-9717)) 2
def cR5 : Cell := right cR4 (mil (-9717)) 2
def cL6 : Cell := left cR5 (mil 151427) 3
def cR6 : Cell := right cR5 (mil 151427) 3
def cL7 : Cell := left cR1 (mil 201903) 3
def cR7 : Cell := right cR1 (mil 201903) 3
def cL8 : Cell := left cL7 (mil 16650) 2
def cR8 : Cell := right cL7 (mil 16650) 2
def cL9 : Cell := left cL8 (mil 100951) 3
def cR9 : Cell := right cL8 (mil 100951) 3
def cL10 : Cell := left cR9 (mil 7861) 2
def cR10 : Cell := right cR9 (mil 7861) 2
def cL11 : Cell := left cL10 (mil 151427) 3
def cR11 : Cell := right cL10 (mil 151427) 3
def cL12 : Cell := left cR11 (mil 60000) 1
def cR12 : Cell := right cR11 (mil 60000) 1

end DHK4.Cover.Cov.B5_47_R
