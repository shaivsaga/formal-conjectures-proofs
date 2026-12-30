module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_40_R

def r0 : Root := ⟨562000, 568000, 50000, 70000, 5938, 20000, (-30804), 34467, 476505⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 1831) 2
def cR1 : Cell := right k0 (mil 1831) 2
def cL2 : Cell := left cL1 (mil 238252) 3
def cR2 : Cell := right cL1 (mil 238252) 3
def cL3 : Cell := left cL2 (mil (-14487)) 2
def cR3 : Cell := right cL2 (mil (-14487)) 2
def cL4 : Cell := left cR3 (mil 119126) 3
def cR4 : Cell := right cR3 (mil 119126) 3

end DHK4.Cover.Cov.B5_40_R
