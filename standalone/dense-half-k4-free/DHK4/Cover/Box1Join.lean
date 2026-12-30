module

public import DHK4.FinalJoin
public import DHK4.Cover.CovSound
public import DHK4.Cover.B1_00
public import DHK4.Cover.B1_01
public import DHK4.Cover.B1_02
public import DHK4.Cover.B1_03
public import DHK4.Cover.B1_04
public import DHK4.Cover.B1_05
public import DHK4.Cover.B1_06
public import DHK4.Cover.B1_07
public import DHK4.Cover.B1_08

/-! Exact `DHK4.CoverBox1` from the 9 verified Box 1 tiles via `CovSound.cov_sound`. -/

@[expose] public section

namespace DHK4.Cover.Cov

private def b1Tiles : List Quad := [
  ⟨1 / 2 + (70000 : ℕ) / 1000000, 1 / 2 + (70668 : ℕ) / 1000000, (514000 : ℕ) / 1000000, (515250 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (70000 : ℕ) / 1000000, 1 / 2 + (70668 : ℕ) / 1000000, (515250 : ℕ) / 1000000, (516500 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (70668 : ℕ) / 1000000, 1 / 2 + (75000 : ℕ) / 1000000, (514000 : ℕ) / 1000000, (516500 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (75000 : ℕ) / 1000000, 1 / 2 + (80000 : ℕ) / 1000000, (514000 : ℕ) / 1000000, (516500 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (80000 : ℕ) / 1000000, 1 / 2 + (85000 : ℕ) / 1000000, (514000 : ℕ) / 1000000, (516500 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (85000 : ℕ) / 1000000, 1 / 2 + (100000 : ℕ) / 1000000, (514000 : ℕ) / 1000000, (516500 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (100000 : ℕ) / 1000000, 1 / 2 + (112800 : ℕ) / 1000000, (514000 : ℕ) / 1000000, (516500 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (70000 : ℕ) / 1000000, 1 / 2 + (100000 : ℕ) / 1000000, (516500 : ℕ) / 1000000, (519000 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (100000 : ℕ) / 1000000, 1 / 2 + (112800 : ℕ) / 1000000, (516500 : ℕ) / 1000000, (519000 : ℕ) / 1000000⟩
]

private theorem b1Tiles_ok : ∀ q ∈ b1Tiles, q.R := by
  intro q hq
  simp only [b1Tiles, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact B1_00.rect
  · exact B1_01.rect
  · exact B1_02.rect
  · exact B1_03.rect
  · exact B1_04.rect
  · exact B1_05.rect
  · exact B1_06.rect
  · exact B1_07.rect
  · exact B1_08.rect

private def b1Plan : Cut :=
  .h (516500 / 1000000)
    (.d (570668 / 1000000) (.h (515250 / 1000000) (.t 0) (.t 1))
      (.d (575000 / 1000000) (.t 2)
        (.d (580000 / 1000000) (.t 3)
          (.d (585000 / 1000000) (.t 4)
            (.d (600000 / 1000000) (.t 5) (.t 6))))))
    (.d (600000 / 1000000) (.t 7) (.t 8))

theorem coverBox1_proved : DHK4.CoverBox1 :=
  cov_sound b1Tiles_ok b1Plan (q := box1) (by decide +kernel)

end DHK4.Cover.Cov
