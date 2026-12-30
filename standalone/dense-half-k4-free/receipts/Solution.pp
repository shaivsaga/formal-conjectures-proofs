∀ (ε : Real)
  (hε :
    @LT.lt.{0} Real Real.instLT
      (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) ε),
  @Exists.{1} Nat fun (N : Nat) =>
    ∀ (n : Nat),
      @GE.ge.{0} Nat instLENat n N →
        ∀ (G : SimpleGraph.{0} (Fin n)),
          @SimpleGraph.CliqueFree.{0} (Fin n) G
              (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) →
            @Exists.{1} (Finset.{0} (Fin n)) fun (A : Finset.{0} (Fin n)) =>
              And
                (@LE.le.{0} Int Int.instLEInt
                  (@abs.{0} Int instLatticeInt Int.instAddGroup
                    (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub)
                      (@Nat.cast.{0} Int instNatCastInt (@Finset.card.{0} (Fin n) A))
                      (@Nat.cast.{0} Int instNatCastInt
                        (@Finset.card.{0} (Fin n)
                          (@Compl.compl.{0} (Finset.{0} (Fin n))
                            (@BooleanAlgebra.toCompl.{0} (Finset.{0} (Fin n))
                              (@Finset.booleanAlgebra.{0} (Fin n) (Fin.fintype n)
                                (instDecidableEqFin n)))
                            A)))))
                  (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
                (And
                  (@LE.le.{0} Real Real.instLE
                    (@Nat.cast.{0} Real Real.instNatCast (@Arxiv.«2611.07082».innerEdges n G A))
                    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                        (@HDiv.hDiv.{0, 0, 0} Real Real Real
                          (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                          (@OfNat.ofNat.{0} Real (nat_lit 425)
                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 425) Real.instNatCast
                              (@Nat.instAtLeastTwoHAddOfNat
                                (@OfNat.ofNat.{0} Nat (nat_lit 424) (instOfNatNat (nat_lit 424)))
                                (@Nat.instNeZeroSucc
                                  (@OfNat.ofNat.{0} Nat (nat_lit 423)
                                    (instOfNatNat (nat_lit 423)))))))
                          (@OfNat.ofNat.{0} Real (nat_lit 6498)
                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 6498) Real.instNatCast
                              (@Nat.instAtLeastTwoHAddOfNat
                                (@OfNat.ofNat.{0} Nat (nat_lit 6497) (instOfNatNat (nat_lit 6497)))
                                (@Nat.instNeZeroSucc
                                  (@OfNat.ofNat.{0} Nat (nat_lit 6496)
                                    (instOfNatNat (nat_lit 6496))))))))
                        ε)
                      (@HPow.hPow.{0, 0, 0} Real Nat Real
                        (@instHPow.{0, 0} Real Nat
                          (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))
                        (@Nat.cast.{0} Real Real.instNatCast n)
                        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))))
                  (@LE.le.{0} Real Real.instLE
                    (@Nat.cast.{0} Real Real.instNatCast
                      (@Arxiv.«2611.07082».innerEdges n G
                        (@Compl.compl.{0} (Finset.{0} (Fin n))
                          (@BooleanAlgebra.toCompl.{0} (Finset.{0} (Fin n))
                            (@Finset.booleanAlgebra.{0} (Fin n) (Fin.fintype n)
                              (instDecidableEqFin n)))
                          A)))
                    (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
                      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                        (@HDiv.hDiv.{0, 0, 0} Real Real Real
                          (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                          (@OfNat.ofNat.{0} Real (nat_lit 425)
                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 425) Real.instNatCast
                              (@Nat.instAtLeastTwoHAddOfNat
                                (@OfNat.ofNat.{0} Nat (nat_lit 424) (instOfNatNat (nat_lit 424)))
                                (@Nat.instNeZeroSucc
                                  (@OfNat.ofNat.{0} Nat (nat_lit 423)
                                    (instOfNatNat (nat_lit 423)))))))
                          (@OfNat.ofNat.{0} Real (nat_lit 6498)
                            (@instOfNatAtLeastTwo.{0} Real (nat_lit 6498) Real.instNatCast
                              (@Nat.instAtLeastTwoHAddOfNat
                                (@OfNat.ofNat.{0} Nat (nat_lit 6497) (instOfNatNat (nat_lit 6497)))
                                (@Nat.instNeZeroSucc
                                  (@OfNat.ofNat.{0} Nat (nat_lit 6496)
                                    (instOfNatNat (nat_lit 6496))))))))
                        ε)
                      (@HPow.hPow.{0, 0, 0} Real Nat Real
                        (@instHPow.{0, 0} Real Nat
                          (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))
                        (@Nat.cast.{0} Real Real.instNatCast n)
                        (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))
