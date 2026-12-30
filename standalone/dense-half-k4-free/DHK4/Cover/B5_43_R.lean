module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B5_43_R

def r0 : Root := ⟨554000, 562000, 24000, 30000, 9150, 41000, (-29544), 44255, 516678⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 7355) 2
def cR1 : Cell := right k0 (mil 7355) 2
def cL2 : Cell := left cR1 (mil 258339) 3
def cR2 : Cell := right cR1 (mil 258339) 3
def cL3 : Cell := left cL2 (mil 25805) 2
def cR3 : Cell := right cL2 (mil 25805) 2
def cL4 : Cell := left cR3 (mil 129169) 3
def cR4 : Cell := right cR3 (mil 129169) 3
def cL5 : Cell := left cR4 (mil 35030) 2
def cR5 : Cell := right cR4 (mil 35030) 2
def cL6 : Cell := left cR5 (mil 193754) 3
def cR6 : Cell := right cR5 (mil 193754) 3
def cL7 : Cell := left cR6 (mil 39642) 2
def cR7 : Cell := right cR6 (mil 39642) 2
def cL8 : Cell := left cL7 (mil 226046) 3
def cR8 : Cell := right cL7 (mil 226046) 3
def cL9 : Cell := left cR7 (mil 226046) 3
def cR9 : Cell := right cR7 (mil 226046) 3
def cL10 : Cell := left cR9 (mil 41948) 2
def cR10 : Cell := right cR9 (mil 41948) 2
def cL11 : Cell := left cR10 (mil 242192) 3
def cR11 : Cell := right cR10 (mil 242192) 3
def cL12 : Cell := left cR2 (mil 25805) 2
def cR12 : Cell := right cR2 (mil 25805) 2
def cL13 : Cell := left cR12 (mil 387508) 3
def cR13 : Cell := right cR12 (mil 387508) 3
def cL14 : Cell := left cL13 (mil 35030) 2
def cR14 : Cell := right cL13 (mil 35030) 2
def cL15 : Cell := left cR14 (mil 322923) 3
def cR15 : Cell := right cR14 (mil 322923) 3
def cL16 : Cell := left cL15 (mil 39642) 2
def cR16 : Cell := right cL15 (mil 39642) 2
def cL17 : Cell := left cR16 (mil 290631) 3
def cR17 : Cell := right cR16 (mil 290631) 3
def cL18 : Cell := left cL17 (mil 41948) 2
def cR18 : Cell := right cL17 (mil 41948) 2
def cL19 : Cell := left cR18 (mil 274485) 3
def cR19 : Cell := right cR18 (mil 274485) 3
def cL20 : Cell := left cL19 (mil 27000) 1
def cR20 : Cell := right cL19 (mil 27000) 1
def cL21 : Cell := left cL20 (mil 558000) 0
def cR21 : Cell := right cL20 (mil 558000) 0
def cL22 : Cell := left cL21 (mil 43101) 2
def cR22 : Cell := right cL21 (mil 43101) 2
def cL23 : Cell := left cR17 (mil 41948) 2
def cR23 : Cell := right cR17 (mil 41948) 2
def cL24 : Cell := left cR23 (mil 306777) 3
def cR24 : Cell := right cR23 (mil 306777) 3

end DHK4.Cover.Cov.B5_43_R
