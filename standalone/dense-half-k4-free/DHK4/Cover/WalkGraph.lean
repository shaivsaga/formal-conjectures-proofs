module

public import DHK4.Cover.WalkVec

@[expose] public section

set_option linter.unusedVariables false

namespace DHK4.Cover.Walk

open DenseHalfK4Free
open scoped BigOperators

/-- The order used by the deletion walk. -/
def pre {k : ℕ} (M : Fin k → ℝ) (x y : Fin k) : Prop :=
  M x < M y ∨ (M x = M y ∧ x < y)

theorem pre_le {k : ℕ} {M : Fin k → ℝ} {x y : Fin k} (h : pre M x y) : M x ≤ M y := by
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem pre_trans {k : ℕ} {M : Fin k → ℝ} {x y z : Fin k}
    (hxy : pre M x y) (hyz : pre M y z) : pre M x z := by
  rcases hxy with hxy | ⟨hxy, hxy'⟩ <;>
    rcases hyz with hyz | ⟨hyz, hyz'⟩
  · exact Or.inl (hxy.trans hyz)
  · exact Or.inl (hyz ▸ hxy)
  · exact Or.inl (hxy ▸ hyz)
  · exact Or.inr ⟨hxy.trans hyz, hxy'.trans hyz'⟩

/-- A deletion charged to a later high vertex and a low pivot. -/
def del {k : ℕ} (W : WeightedK4Free k) (h : ℝ) (M : Fin k → ℝ)
    (pivot : Fin k → Fin k) (x y : Fin k) : Prop :=
  h / 3 ≤ M x ∧ pre M y x ∧ ¬ W.G.Adj (pivot x) y

/-- The graph left after the walk deletions. -/
def graph {k : ℕ} (W : WeightedK4Free k) (h : ℝ) (M : Fin k → ℝ)
    (pivot : Fin k → Fin k) : SimpleGraph (Fin k) where
  Adj x y := W.G.Adj x y ∧ ¬ del W h M pivot x y ∧ ¬ del W h M pivot y x
  symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.2, e.2.1⟩⟩
  loopless := ⟨fun x e => W.G.loopless.irrefl x e.1⟩

noncomputable instance graphDecidable {k : ℕ} (W : WeightedK4Free k) (h : ℝ)
    (M : Fin k → ℝ) (pivot : Fin k → Fin k) : DecidableRel (graph W h M pivot).Adj :=
  fun _ _ => Classical.propDecidable _

/-- On a high triangle, the three missing low masses sum to at least the low mass. -/
theorem miss_triple {k : ℕ} (W : WeightedK4Free k) {Z : Fin k → ℝ} {h : ℝ}
    (hZ : ∀ z, 0 ≤ Z z) (hZm : ∑ z, Z z = h)
    (hZhigh : ∀ z, Z z ≠ 0 → W.deg z < 1 / 2)
    {M : Fin k → ℝ} (hM : ∀ x, M x = h - nb W.G Z x)
    {a b c : Fin k} (ha : ¬ W.deg a < 1 / 2) (hb : ¬ W.deg b < 1 / 2)
    (hc : ¬ W.deg c < 1 / 2)
    (hab : W.G.Adj a b) (hac : W.G.Adj a c) (hbc : W.G.Adj b c) :
    h ≤ M a + M b + M c := by
  have hpt : ∀ z, Z z ≤
      (Z z - if W.G.Adj a z then Z z else 0) +
      (Z z - if W.G.Adj b z then Z z else 0) +
      (Z z - if W.G.Adj c z then Z z else 0) := by
    intro z
    by_cases hza : W.G.Adj a z
    · by_cases hzb : W.G.Adj b z
      · by_cases hzc : W.G.Adj c z
        · exfalso
          exact W.no_k4 hab hac hza hbc hzb hzc
        · simp [hza, hzb, hzc]
      · simp [hza, hzb]
        split_ifs <;> linarith [hZ z]
    · simp [hza]
      split_ifs <;> linarith [hZ z]
  have hs := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpt z)
  have hsum (x : Fin k) :
      (∑ z, (Z z - if W.G.Adj x z then Z z else 0)) =
        h - nb W.G Z x := by
    rw [Finset.sum_sub_distrib, hZm]
    rfl
  simp only [Finset.sum_add_distrib] at hs
  rw [hsum a, hsum b, hsum c] at hs
  rw [← hM a, ← hM b, ← hM c] at hs
  rw [hZm] at hs
  linarith

theorem pre_total {k : ℕ} {M : Fin k → ℝ} {x y : Fin k} (hxy : x ≠ y) :
    pre M x y ∨ pre M y x := by
  unfold pre
  rcases lt_trichotomy (M x) (M y) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne hxy with hxy' | hxy'
    · exact Or.inl (Or.inr ⟨h, hxy'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hxy'⟩)
  · exact Or.inr (Or.inl h)

/-- The ordered deletion graph has no triangle on a high profile. -/
theorem graph_triFree {k : ℕ} (W : WeightedK4Free k) {Z : Fin k → ℝ} {h : ℝ}
    (hZ : ∀ z, 0 ≤ Z z) (hZm : ∑ z, Z z = h)
    (hZhigh : ∀ z, Z z ≠ 0 → W.deg z < 1 / 2)
    {M : Fin k → ℝ} (hM : ∀ x, M x = h - nb W.G Z x)
    (pivot : Fin k → Fin k)
    (hpiv : ∀ x, ¬ W.deg x < 1 / 2 → W.G.Adj x (pivot x) ∧ W.deg (pivot x) < 1 / 2)
    {X : Fin k → ℝ} (hX : ∀ x, X x ≠ 0 → ¬ W.deg x < 1 / 2) :
    TriFreeOn (graph W h M pivot) X := by
  intro a b c ha hb hc hab hac hbc
  have habG := hab.1
  have hacG := hac.1
  have hbcG := hbc.1
  have hmiss := miss_triple W hZ hZm hZhigh hM
      (hX a ha) (hX b hb) (hX c hc) habG hacG hbcG
  have kill_c : pre M a c → pre M b c → False := by
    intro pac pbc
    have hMc : h / 3 ≤ M c := by
      have h1 := pre_le pac
      have h2 := pre_le pbc
      linarith
    have hp := hpiv c (hX c hc)
    have hpa : W.G.Adj (pivot c) a := by
      by_contra hn
      exact hac.2.2 ⟨hMc, pac, hn⟩
    have hpb : W.G.Adj (pivot c) b := by
      by_contra hn
      exact hbc.2.2 ⟨hMc, pbc, hn⟩
    exact W.no_k4 habG hacG hpa.symm hbcG hpb.symm hp.1
  have kill_a : pre M c a → pre M b a → False := by
    intro pca pba
    have hMa : h / 3 ≤ M a := by
      have h1 := pre_le pca
      have h2 := pre_le pba
      linarith
    have hp := hpiv a (hX a ha)
    have hpa : W.G.Adj (pivot a) c := by
      by_contra hn
      exact hac.2.1 ⟨hMa, pca, hn⟩
    have hpb : W.G.Adj (pivot a) b := by
      by_contra hn
      exact hab.2.1 ⟨hMa, pba, hn⟩
    exact W.no_k4 habG hacG hp.1 hbcG hpb.symm hpa.symm
  have kill_b : pre M a b → pre M c b → False := by
    intro pab pcb
    have hMb : h / 3 ≤ M b := by
      have h1 := pre_le pab
      have h2 := pre_le pcb
      linarith
    have hp := hpiv b (hX b hb)
    have hpa : W.G.Adj (pivot b) a := by
      by_contra hn
      exact hab.2.2 ⟨hMb, pab, hn⟩
    have hpc : W.G.Adj (pivot b) c := by
      by_contra hn
      exact hbc.2.1 ⟨hMb, pcb, hn⟩
    exact W.no_k4 habG hacG hpa.symm hbcG hp.1 hpc.symm
  rcases pre_total habG.ne with pab | pba
  · rcases pre_total hbcG.ne with pbc | pcb
    · exact kill_c (pre_trans pab pbc) pbc
    · rcases pre_total hacG.ne with pac | pca
      · exact kill_b pab pcb
      · exact kill_b pab (pre_trans pca pab)
  · rcases pre_total hbcG.ne with pbc | pcb
    · rcases pre_total hacG.ne with pac | pca
      · exact kill_c pac pbc
      · exact kill_a pca (pre_trans pbc pca)
    · exact kill_a (pre_trans pcb pba) pba

end DHK4.Cover.Walk
