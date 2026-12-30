module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_45_R

def r0 : Root := ⟨586000, 592000, 30000, 50000, 6869, 27500, (-36084), 43536, 403806⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 3726) 2
def cR1 : Cell := right k0 (mil 3726) 2
def cL2 : Cell := left cL1 (mil 201903) 3
def cR2 : Cell := right cL1 (mil 201903) 3
def cL3 : Cell := left cL2 (mil (-16179)) 2
def cR3 : Cell := right cL2 (mil (-16179)) 2
def cL4 : Cell := left cR3 (mil 100951) 3
def cR4 : Cell := right cR3 (mil 100951) 3
def cL5 : Cell := left cR4 (mil (-6227)) 2
def cR5 : Cell := right cR4 (mil (-6227)) 2
def cL6 : Cell := left cR5 (mil 151427) 3
def cR6 : Cell := right cR5 (mil 151427) 3
def cL7 : Cell := left cL6 (mil (-1251)) 2
def cR7 : Cell := right cL6 (mil (-1251)) 2
def cL8 : Cell := left cR6 (mil (-1251)) 2
def cR8 : Cell := right cR6 (mil (-1251)) 2
def cL9 : Cell := left cR1 (mil 201903) 3
def cR9 : Cell := right cR1 (mil 201903) 3

end DHK4.Cover.Cov.B5_45_R
