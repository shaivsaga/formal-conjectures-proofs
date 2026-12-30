module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_19_R

def r0 : Root := ⟨612000, 620000, 50000, 70000, 6471, 20000, (-42729), 33934, 364077⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-4398)) 2
def cR1 : Cell := right k0 (mil (-4398)) 2
def cL2 : Cell := left cR1 (mil 182038) 3
def cR2 : Cell := right cR1 (mil 182038) 3
def cL3 : Cell := left cR2 (mil 14768) 2
def cR3 : Cell := right cR2 (mil 14768) 2
def cL4 : Cell := left cL3 (mil 273057) 3
def cR4 : Cell := right cL3 (mil 273057) 3
def cL5 : Cell := left cL4 (mil 5185) 2
def cR5 : Cell := right cL4 (mil 5185) 2
def cL6 : Cell := left cL5 (mil 227547) 3
def cR6 : Cell := right cL5 (mil 227547) 3
def cL7 : Cell := left cL6 (mil 393) 2
def cR7 : Cell := right cL6 (mil 393) 2
def cL8 : Cell := left cL7 (mil 60000) 1
def cR8 : Cell := right cL7 (mil 60000) 1
def cL9 : Cell := left cL8 (mil 204792) 3
def cR9 : Cell := right cL8 (mil 204792) 3

end DHK4.Cover.Cov.B6_19_R
