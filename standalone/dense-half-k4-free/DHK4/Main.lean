module

public import DHK4.FinalJoin
public import DHK4.Cover.Box1Join
public import DHK4.Cover.Box2Join
public import DHK4.Cover.Box3Join
public import DHK4.Cover.Box4Join
public import DHK4.Cover.Box5Join
public import DHK4.Cover.Box6Join
public import DHK4.Shoulder.HShoulder

/-!
# Complete, zero-hypothesis proof of DenseHalfK4Free (425/6498)
-/

@[expose] public section

namespace DHK4

/-- Unconditional proof of `k4_free_balanced_bipartition` with constant `425 / 6498`. -/
theorem k4_free_balanced_bipartition_proved
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      ∃ A : Finset (Fin n), |(A.card : ℤ) - (Aᶜ.card : ℤ)| ≤ 1 ∧
        (innerEdges G A : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 ∧
        (innerEdges G Aᶜ : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 :=
  k4_free_balanced_bipartition_final
    Cover.Cov.coverBox1_proved
    Cover.Cov.coverBox2_proved
    Cover.Cov.coverBox3_proved
    Cover.Cov.coverBox4_proved
    Cover.Cov.coverBox5_proved
    Cover.Cov.coverBox6_proved
    Shoulder.hShoulder
    ε hε

end DHK4
