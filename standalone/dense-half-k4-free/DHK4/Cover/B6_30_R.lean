module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_30_R

def r0 : Root := ⟨594000, 600000, 50000, 70000, 6264, 20000, (-37929), 34141, 388730⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-1894)) 2
def cR1 : Cell := right k0 (mil (-1894)) 2
def cL2 : Cell := left cL1 (mil 194365) 3
def cR2 : Cell := right cL1 (mil 194365) 3
def cL3 : Cell := left cR1 (mil 194365) 3
def cR3 : Cell := right cR1 (mil 194365) 3
def cL4 : Cell := left cL3 (mil 16123) 2
def cR4 : Cell := right cL3 (mil 16123) 2
def cL5 : Cell := left cL4 (mil 97182) 3
def cR5 : Cell := right cL4 (mil 97182) 3
def cL6 : Cell := left cR5 (mil 7114) 2
def cR6 : Cell := right cR5 (mil 7114) 2
def cL7 : Cell := left cL6 (mil 145773) 3
def cR7 : Cell := right cL6 (mil 145773) 3
def cL8 : Cell := left cR7 (mil 60000) 1
def cR8 : Cell := right cR7 (mil 60000) 1
def cL9 : Cell := left cL8 (mil 2610) 2
def cR9 : Cell := right cL8 (mil 2610) 2
def cL10 : Cell := left cL9 (mil 170069) 3
def cR10 : Cell := right cL9 (mil 170069) 3

end DHK4.Cover.Cov.B6_30_R
