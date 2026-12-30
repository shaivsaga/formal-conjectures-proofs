module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_33_R

def r0 : Root := ⟨528437, 528875, 52500, 53750, 7054, 24500, (-23020), 32101, 806613⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 403306) 3
def cR1 : Cell := right k0 (mil 403306) 3
def cL2 : Cell := left cR1 (mil 4540) 2
def cR2 : Cell := right cR1 (mil 4540) 2
def cL3 : Cell := left cR2 (mil 604959) 3
def cR3 : Cell := right cR2 (mil 604959) 3
def cL4 : Cell := left cL3 (mil 18320) 2
def cR4 : Cell := right cL3 (mil 18320) 2
def cL5 : Cell := left cR4 (mil 504132) 3
def cR5 : Cell := right cR4 (mil 504132) 3
def cL6 : Cell := left cL5 (mil 25210) 2
def cR6 : Cell := right cL5 (mil 25210) 2
def cL7 : Cell := left cR6 (mil 453719) 3
def cR7 : Cell := right cR6 (mil 453719) 3
def cL8 : Cell := left cL7 (mil 28655) 2
def cR8 : Cell := right cL7 (mil 28655) 2
def cL9 : Cell := left cR8 (mil 428512) 3
def cR9 : Cell := right cR8 (mil 428512) 3
def cL10 : Cell := left cL9 (mil 30378) 2
def cR10 : Cell := right cL9 (mil 30378) 2
def cL11 : Cell := left cR10 (mil 415909) 3
def cR11 : Cell := right cR10 (mil 415909) 3

end DHK4.Cover.Cov.B3_33_R
