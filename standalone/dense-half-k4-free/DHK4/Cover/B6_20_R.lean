module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_20_R

def r0 : Root := ⟨594000, 600000, 36000, 43000, 8092, 30500, (-37929), 39313, 388730⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 692) 2
def cR1 : Cell := right k0 (mil 692) 2
def cL2 : Cell := left cL1 (mil 194365) 3
def cR2 : Cell := right cL1 (mil 194365) 3
def cL3 : Cell := left cL2 (mil (-18619)) 2
def cR3 : Cell := right cL2 (mil (-18619)) 2
def cL4 : Cell := left cR3 (mil 97182) 3
def cR4 : Cell := right cR3 (mil 97182) 3
def cL5 : Cell := left cR4 (mil (-8964)) 2
def cR5 : Cell := right cR4 (mil (-8964)) 2
def cL6 : Cell := left cR5 (mil 145773) 3
def cR6 : Cell := right cR5 (mil 145773) 3

end DHK4.Cover.Cov.B6_20_R
