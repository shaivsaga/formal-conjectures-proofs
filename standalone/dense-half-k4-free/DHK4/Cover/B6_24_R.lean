module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B6_24_R

def r0 : Root := ⟨606000, 612000, 50000, 70000, 6400, 20000, (-40777), 34005, 371138⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil (-3386)) 2
def cR1 : Cell := right k0 (mil (-3386)) 2
def cL2 : Cell := left cR1 (mil 185569) 3
def cR2 : Cell := right cR1 (mil 185569) 3
def cL3 : Cell := left cR2 (mil 15309) 2
def cR3 : Cell := right cR2 (mil 15309) 2
def cL4 : Cell := left cL3 (mil 278353) 3
def cR4 : Cell := right cL3 (mil 278353) 3
def cL5 : Cell := left cL4 (mil 5961) 2
def cR5 : Cell := right cL4 (mil 5961) 2
def cL6 : Cell := left cL5 (mil 231961) 3
def cR6 : Cell := right cL5 (mil 231961) 3
def cL7 : Cell := left cL6 (mil 1287) 2
def cR7 : Cell := right cL6 (mil 1287) 2
def cL8 : Cell := left cL7 (mil 60000) 1
def cR8 : Cell := right cL7 (mil 60000) 1
def cL9 : Cell := left cL8 (mil 208765) 3
def cR9 : Cell := right cL8 (mil 208765) 3
def cL10 : Cell := left cL9 (mil (-1050)) 2
def cR10 : Cell := right cL9 (mil (-1050)) 2
def cL11 : Cell := left cL10 (mil 55000) 1
def cR11 : Cell := right cL10 (mil 55000) 1

end DHK4.Cover.Cov.B6_24_R
