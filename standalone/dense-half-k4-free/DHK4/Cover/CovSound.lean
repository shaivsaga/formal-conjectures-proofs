module

public import DHK4.Cover.CovSign
public import DHK4.FinalJoin

/-! # COVER checker: all leaves, tiles, tilings

`tile_sound` turns one accepted tile into a `Rect`. `cov_sound` joins any number of tiles of any size.
`cover_boxes` gives the six boxes of `FinalJoin`. The only inputs are Boolean checks. -/

@[expose] public section

namespace DHK4.Cover.Cov
open DenseHalfK4Free

/-- All leaves: scalar and sign. -/
inductive Lf where
  | sc (x : Leaf)
  | sg (x : Sg)

def lfOK (c : Cell) : Lf → Bool
  | .sc x => leafOK H0R.Cell.slabs c x
  | .sg x => x.ok c

theorem lf_sound : Sound lfOK := by
  intro k W c x hF hc I h
  cases x with
  | sc x => exact scalar_sound W c x hF hc I h
  | sg x => exact sg_sound hF hc I h

/-- An accepted tile is a proved rectangle. -/
theorem tile_sound (r : Root) (t : Tree Lf) (h1 : r.ok = true) (h2 : run lfOK t r.cell = true) :
    DHK4.Rect (1 / 2 + (r.e : ℚ) / 1000000) (1 / 2 + (r.E : ℚ) / 1000000) ((r.l : ℚ) / 1000000)
      ((r.u : ℚ) / 1000000) := cert_sound lf_sound r t h1 h2

/-- Check a large tree piece by piece. -/
theorem run_sp {ax : ℕ} {m : ℚ} {a b : Tree Lf} {c : Cell} (ha : run lfOK a (left c m ax) = true)
    (hb : run lfOK b (right c m ax) = true) : run lfOK (.sp ax m a b) c = true :=
  (Bool.and_eq_true _ _).mpr ⟨ha, hb⟩

/-! ## Tilings -/

/-- `m₀, m₁` density, `h₀, h₁` low mass. -/
structure Quad where
  m0 : ℚ
  m1 : ℚ
  h0 : ℚ
  h1 : ℚ

def Quad.R (q : Quad) : Prop := DHK4.Rect q.m0 q.m1 q.h0 q.h1

/-- A plan that cuts a box down to tiles: `t i` is tile number `i`, `d` cuts the density, `h` the low mass. -/
inductive Cut where
  | t (i : Nat)
  | d (m : ℚ) (a b : Cut)
  | h (m : ℚ) (a b : Cut)

def cov (T : List Quad) : Cut → Quad → Bool
  | .t i, q => match T[i]? with
    | some p => decide (p.m0 ≤ q.m0 ∧ q.m1 ≤ p.m1 ∧ p.h0 ≤ q.h0 ∧ q.h1 ≤ p.h1)
    | none => false
  | .d m a b, q => cov T a { q with m1 := m } && cov T b { q with m0 := m }
  | .h m a b, q => cov T a { q with h1 := m } && cov T b { q with h0 := m }

/-- Tiles that cover a box prove the box. Tiles may overlap and stick out. -/
theorem cov_sound {T : List Quad} (hT : ∀ q ∈ T, q.R) (p : Cut) : ∀ {q : Quad}, cov T p q = true → q.R := by
  induction p with
  | t i =>
    intro q h
    simp only [cov] at h
    split at h
    · next p hp =>
      simp only [decide_eq_true_eq] at h
      exact (hT p (List.mem_of_getElem? hp)).mono h.1 h.2.1 h.2.2.1 h.2.2.2
    · exact absurd h Bool.false_ne_true
  | d m a b iha ihb =>
    intro q h
    simp only [cov, Bool.and_eq_true] at h
    exact Rect.joinM (iha (q := { q with m1 := m }) h.1) (ihb (q := { q with m0 := m }) h.2)
  | h m a b iha ihb =>
    intro q h
    simp only [cov, Bool.and_eq_true] at h
    exact Rect.joinL (iha (q := { q with h1 := m }) h.1) (ihb (q := { q with h0 := m }) h.2)

def box1 : Quad := ⟨57 / 100, 383 / 625, 257 / 500, 519 / 1000⟩
def box2 : Quad := ⟨11 / 20, 383 / 625, 519 / 1000, 66 / 125⟩
def box3 : Quad := ⟨27 / 50, 383 / 625, 66 / 125, 271 / 500⟩
def box4 : Quad := ⟨107 / 200, 383 / 625, 271 / 500, 277 / 500⟩
def box5 : Quad := ⟨131 / 250, mThmHLoQ, 277 / 500, 297 / 500⟩
def box6 : Quad := ⟨131 / 250, 6103 / 10000, 297 / 500, 31 / 50⟩

/-- The six open boxes of `FinalJoin`, from proved tiles and checked cutting plans. -/
theorem cover_boxes {T : List Quad} (hT : ∀ q ∈ T, q.R) {p1 p2 p3 p4 p5 p6 : Cut}
    (h1 : cov T p1 box1 = true) (h2 : cov T p2 box2 = true) (h3 : cov T p3 box3 = true)
    (h4 : cov T p4 box4 = true) (h5 : cov T p5 box5 = true) (h6 : cov T p6 box6 = true) :
    CoverBox1 ∧ CoverBox2 ∧ CoverBox3 ∧ CoverBox4 ∧ CoverBox5 ∧ CoverBox6 :=
  ⟨cov_sound hT p1 h1, cov_sound hT p2 h2, cov_sound hT p3 h3, cov_sound hT p4 h4, cov_sound hT p5 h5,
    cov_sound hT p6 h6⟩

end DHK4.Cover.Cov
