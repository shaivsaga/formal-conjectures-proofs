module

public import DHK4.Cover.WalkPath

@[expose] public section

namespace DHK4.Cover.Walk

open DenseHalfK4Free

theorem continuous_affine_ee {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (A R : Fin k → ℝ) :
    Continuous (fun θ : ℝ => ee G (fun v => A v + θ * R v)) := by
  apply continuous_ee G
  intro v
  fun_prop

theorem continuous_complement_affine_ee {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (A R : Fin k → ℝ) :
    Continuous (fun θ : ℝ => ee G (fun v => A v + (1 - θ) * R v)) := by
  apply continuous_ee G
  intro v
  fun_prop

end DHK4.Cover.Walk
