module

public import DHK4.FinalJoin
public import DHK4.Cover.CovSound
public import DHK4.Cover.B4_00
public import DHK4.Cover.B4_01
public import DHK4.Cover.B4_02
public import DHK4.Cover.B4_03
public import DHK4.Cover.B4_04
public import DHK4.Cover.B4_05
public import DHK4.Cover.B4_06
public import DHK4.Cover.B4_07

/-! Exact `DHK4.CoverBox4` from the 8 verified Box4 tiles via `CovSound.cov_sound`. -/

@[expose] public section

namespace DHK4.Cover.Cov

private def b4Tiles : List Quad := [
  ⟨1 / 2 + (80000 : ℕ) / 1000000, 1 / 2 + (112800 : ℕ) / 1000000, (542000 : ℕ) / 1000000, (548000 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (60000 : ℕ) / 1000000, 1 / 2 + (80000 : ℕ) / 1000000, (542000 : ℕ) / 1000000, (548000 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (80000 : ℕ) / 1000000, 1 / 2 + (112800 : ℕ) / 1000000, (548000 : ℕ) / 1000000, (554000 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (35000 : ℕ) / 1000000, 1 / 2 + (45000 : ℕ) / 1000000, (548000 : ℕ) / 1000000, (554000 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (60000 : ℕ) / 1000000, 1 / 2 + (80000 : ℕ) / 1000000, (548000 : ℕ) / 1000000, (554000 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (45000 : ℕ) / 1000000, 1 / 2 + (60000 : ℕ) / 1000000, (548000 : ℕ) / 1000000, (554000 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (35000 : ℕ) / 1000000, 1 / 2 + (45000 : ℕ) / 1000000, (542000 : ℕ) / 1000000, (548000 : ℕ) / 1000000⟩,
  ⟨1 / 2 + (45000 : ℕ) / 1000000, 1 / 2 + (60000 : ℕ) / 1000000, (542000 : ℕ) / 1000000, (548000 : ℕ) / 1000000⟩
]

private theorem b4Tiles_ok : ∀ q ∈ b4Tiles, q.R := by
  intro q hq
  simp only [b4Tiles, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact B4_00.rect
  · exact B4_01.rect
  · exact B4_02.rect
  · exact B4_03.rect
  · exact B4_04.rect
  · exact B4_05.rect
  · exact B4_06.rect
  · exact B4_07.rect

private def b4Plan : Cut :=
  (.h (548000 / 1000000) (.d (560000 / 1000000) (.d (545000 / 1000000) (.t 6) (.t 7)) (.d (580000 / 1000000) (.t 1) (.t 0))) (.d (560000 / 1000000) (.d (545000 / 1000000) (.t 3) (.t 5)) (.d (580000 / 1000000) (.t 4) (.t 2))))

theorem coverBox4_proved : DHK4.CoverBox4 :=
  cov_sound b4Tiles_ok b4Plan (q := box4) (by decide +kernel)

end DHK4.Cover.Cov
