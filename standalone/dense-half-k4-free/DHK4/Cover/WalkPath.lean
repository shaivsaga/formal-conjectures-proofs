module

public import DHK4.Cover.WalkRetained
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace DHK4.Cover.Walk

/-- A continuous two-sided path whose endpoints are cheap must cross at a bad point. -/
theorem interior_crossing {f g : ℝ → ℝ} {c : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1))
    (h0 : f 0 ≤ c) (h1 : g 1 ≤ c)
    (hbad : ∀ x, x ∈ Set.Icc 0 1 → c < max (f x) (g x)) :
    ∃ x, x ∈ Set.Ioo 0 1 ∧ f x = g x ∧ c < f x := by
  have hleft : g 0 > f 0 := by
    by_contra hn
    have hg : g 0 ≤ c := le_trans (le_of_not_gt hn) h0
    have hm : max (f 0) (g 0) ≤ c := max_le h0 hg
    exact (not_lt_of_ge hm) (hbad 0 ⟨le_rfl, zero_le_one⟩)
  have hright : f 1 > g 1 := by
    by_contra hn
    have hf : f 1 ≤ c := le_trans (le_of_not_gt hn) h1
    have hm : max (f 1) (g 1) ≤ c := max_le hf h1
    exact (not_lt_of_ge hm) (hbad 1 ⟨zero_le_one, le_rfl⟩)
  have hdiff : ContinuousOn (fun x => f x - g x) (Set.Icc 0 1) := hf.sub hg
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc
    (show (0 : ℝ) ≤ 1 from zero_le_one)
    hdiff
    (show 0 ∈ Set.Icc (f 0 - g 0) (f 1 - g 1) from
      ⟨by linarith, by linarith⟩)
  have hx' : f x = g x := sub_eq_zero.mp hzero
  have hx0 : 0 < x := by
    rcases hx with ⟨hx0, hx1⟩
    by_contra h
    have : x = 0 := le_antisymm (by linarith) hx0
    subst this
    linarith
  have hx1 : x < 1 := by
    rcases hx with ⟨hx0, hx1⟩
    by_contra h
    have : x = 1 := le_antisymm hx1 (by linarith)
    subst this
    linarith
  have hcx := hbad x ⟨hx0.le, hx1.le⟩
  rw [hx', max_self] at hcx
  have hcx' : c < f x := by simpa [hx'] using hcx
  exact ⟨x, ⟨hx0, hx1⟩, hx', hcx'⟩

end DHK4.Cover.Walk
