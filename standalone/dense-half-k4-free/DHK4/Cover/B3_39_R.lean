module

public import DHK4.Cover.CovSound

@[expose] public section

set_option maxRecDepth 100000

namespace DHK4.Cover.Cov.B3_39_R

def r0 : Root := ⟨529312, 529750, 40625, 41250, 8120, 32000, (-23182), 36973, 788085⟩
def k0 : Cell := r0.cell
theorem root_ok : r0.ok = true := by decide +kernel

def cL1 : Cell := left k0 (mil 394042) 3
def cR1 : Cell := right k0 (mil 394042) 3
def cL2 : Cell := left cL1 (mil 6895) 2
def cR2 : Cell := right cL1 (mil 6895) 2
def cL3 : Cell := left cR2 (mil 197021) 3
def cR3 : Cell := right cR2 (mil 197021) 3
def cL4 : Cell := left cR3 (mil 21934) 2
def cR4 : Cell := right cR3 (mil 21934) 2
def cL5 : Cell := left cR4 (mil 295531) 3
def cR5 : Cell := right cR4 (mil 295531) 3
def cL6 : Cell := left cR5 (mil 29453) 2
def cR6 : Cell := right cR5 (mil 29453) 2
def cL7 : Cell := left cR6 (mil 344786) 3
def cR7 : Cell := right cR6 (mil 344786) 3
def cL8 : Cell := left cR7 (mil 33213) 2
def cR8 : Cell := right cR7 (mil 33213) 2
def cL9 : Cell := left cR8 (mil 369414) 3
def cR9 : Cell := right cR8 (mil 369414) 3
def cL10 : Cell := left cR9 (mil 35093) 2
def cR10 : Cell := right cR9 (mil 35093) 2
def cL11 : Cell := left cR10 (mil 381728) 3
def cR11 : Cell := right cR10 (mil 381728) 3
def cL12 : Cell := left cR11 (mil 36033) 2
def cR12 : Cell := right cR11 (mil 36033) 2
def cL13 : Cell := left cR12 (mil 387885) 3
def cR13 : Cell := right cR12 (mil 387885) 3
def cL14 : Cell := left cR1 (mil 6895) 2
def cR14 : Cell := right cR1 (mil 6895) 2
def cL15 : Cell := left cR14 (mil 591063) 3
def cR15 : Cell := right cR14 (mil 591063) 3
def cL16 : Cell := left cL15 (mil 21934) 2
def cR16 : Cell := right cL15 (mil 21934) 2
def cL17 : Cell := left cR16 (mil 492552) 3
def cR17 : Cell := right cR16 (mil 492552) 3
def cL18 : Cell := left cL17 (mil 29453) 2
def cR18 : Cell := right cL17 (mil 29453) 2
def cL19 : Cell := left cR18 (mil 443297) 3
def cR19 : Cell := right cR18 (mil 443297) 3
def cL20 : Cell := left cL19 (mil 33213) 2
def cR20 : Cell := right cL19 (mil 33213) 2
def cL21 : Cell := left cR20 (mil 418669) 3
def cR21 : Cell := right cR20 (mil 418669) 3
def cL22 : Cell := left cL21 (mil 35093) 2
def cR22 : Cell := right cL21 (mil 35093) 2
def cL23 : Cell := left cR22 (mil 406355) 3
def cR23 : Cell := right cR22 (mil 406355) 3
def cL24 : Cell := left cL23 (mil 36033) 2
def cR24 : Cell := right cL23 (mil 36033) 2
def cL25 : Cell := left cR24 (mil 400198) 3
def cR25 : Cell := right cR24 (mil 400198) 3

end DHK4.Cover.Cov.B3_39_R
