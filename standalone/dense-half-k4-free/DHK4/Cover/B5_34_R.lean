module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_34_R

def r0 : Root := ⟨554000, 560000, 30000, 50000, 6627, 27500, (-29129), 43778, 516678⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 7324) 2
def cR1 : Cell := right k0 (mil 7324) 2
def cL2 : Cell := left cR1 (mil 258339) 3
def cR2 : Cell := right cR1 (mil 258339) 3
def cL3 : Cell := left cR2 (mil 25551) 2
def cR3 : Cell := right cR2 (mil 25551) 2
def cL4 : Cell := left cR3 (mil 387508) 3
def cR4 : Cell := right cR3 (mil 387508) 3
def cL5 : Cell := left cL4 (mil 34664) 2
def cR5 : Cell := right cL4 (mil 34664) 2
def cL6 : Cell := left cR5 (mil 322923) 3
def cR6 : Cell := right cR5 (mil 322923) 3

end DHK4.Cover.Cov.B5_34_R
