module

public import DenseHalfK4Free.HighCheck
public import DenseHalfK4Free.HighData0
public import DenseHalfK4Free.HighData1
public import DenseHalfK4Free.HighData2
public import DenseHalfK4Free.HighData3
public import DenseHalfK4Free.HighData4
public import DenseHalfK4Free.HighData5
public import DenseHalfK4Free.HighData6
public import DenseHalfK4Free.HighData7
public import DenseHalfK4Free.HighData8
public import DenseHalfK4Free.HighData9
public import DenseHalfK4Free.HighData10
public import DenseHalfK4Free.HighData11
public import DenseHalfK4Free.HighData12
public import DenseHalfK4Free.HighData13
public import DenseHalfK4Free.HighData14

/-!
# Theorem H, proved

No weighted K4-free graph with `m ≥ 0.6299` (binary64) fails strictly at `c = 425/6498`. The certificate is `high.cert`
(sha256 `83b427423db75827...`, all 513 cells, multipliers unchanged), replayed by the kernel in the `HighData*` modules.
There are no hypotheses besides failure and density: no minimum degree, no T1, no B#.
-/

@[expose] public section

namespace DenseHalfK4Free
namespace High

private theorem ex0 : Excluded (5673634810561351) (5839232168859764) (0) (128) := checkTiles_sound tl0 _ _ _ _ ck0
private theorem ex1 : Excluded (5673634810561351) (5839232168859764) (128) (192) := checkTiles_sound tl1 _ _ _ _ ck1
private theorem ex2 : Excluded (5673634810561351) (5756433489710558) (192) (256) := checkTiles_sound tl2 _ _ _ _ ck2
private theorem ex3 : Excluded (5756433489710558) (5839232168859764) (192) (256) := checkTiles_sound tl3 _ _ _ _ ck3
private theorem ex4 : Excluded (5673634810561351) (5715034150135954) (256) (384) := checkTiles_sound tl4 _ _ _ _ ck4
private theorem ex5 : Excluded (5673634810561351) (5715034150135954) (384) (448) := checkTiles_sound tl5 _ _ _ _ ck5
private theorem ex6 : Excluded (5673634810561351) (5678809728008176) (448) (456) := checkTiles_sound tl6 _ _ _ _ ck6
private theorem ex7 : Excluded (5673634810561351) (5676222269284764) (456) (464) := checkTiles_sound tl7 _ _ _ _ ck7
private theorem ex8 : Excluded (5676222269284764) (5678809728008176) (456) (464) := checkTiles_sound tl8 _ _ _ _ ck8
private theorem ex9 : Excluded (5673634810561351) (5676222269284764) (464) (472) := checkTiles_sound tl9 _ _ _ _ ck9
private theorem ex10 : Excluded (5676222269284764) (5678809728008176) (464) (472) := checkTiles_sound tl10 _ _ _ _ ck10
private theorem ex11 : Excluded (5673634810561351) (5678809728008176) (472) (480) := checkTiles_sound tl11 _ _ _ _ ck11
private theorem ex12 : Excluded (5673634810561351) (5678809728008176) (480) (488) := checkTiles_sound tl12 _ _ _ _ ck12
private theorem ex13 : Excluded (5673634810561351) (5678809728008176) (488) (492) := checkTiles_sound tl13 _ _ _ _ ck13
private theorem ex14 : Excluded (5673634810561351) (5678809728008176) (492) (496) := checkTiles_sound tl14 _ _ _ _ ck14
private theorem ex15 : Excluded (5673634810561351) (5676222269284764) (496) (504) := checkTiles_sound tl15 _ _ _ _ ck15
private theorem ex16 : Excluded (5676222269284764) (5678809728008176) (496) (504) := checkTiles_sound tl16 _ _ _ _ ck16
private theorem ex17 : Excluded (5673634810561351) (5678809728008176) (504) (512) := checkTiles_sound tl17 _ _ _ _ ck17
private theorem ex18 : Excluded (5678809728008176) (5683984645455002) (448) (464) := checkTiles_sound tl18 _ _ _ _ ck18
private theorem ex19 : Excluded (5678809728008176) (5683984645455002) (464) (480) := checkTiles_sound tl19 _ _ _ _ ck19
private theorem ex20 : Excluded (5678809728008176) (5683984645455002) (480) (496) := checkTiles_sound tl20 _ _ _ _ ck20
private theorem ex21 : Excluded (5678809728008176) (5683984645455002) (496) (512) := checkTiles_sound tl21 _ _ _ _ ck21
private theorem ex22 : Excluded (5683984645455002) (5694334480348652) (448) (464) := checkTiles_sound tl22 _ _ _ _ ck22
private theorem ex23 : Excluded (5683984645455002) (5694334480348652) (464) (480) := checkTiles_sound tl23 _ _ _ _ ck23
private theorem ex24 : Excluded (5683984645455002) (5694334480348652) (480) (496) := checkTiles_sound tl24 _ _ _ _ ck24
private theorem ex25 : Excluded (5683984645455002) (5694334480348652) (496) (512) := checkTiles_sound tl25 _ _ _ _ ck25
private theorem ex26 : Excluded (5694334480348652) (5715034150135954) (448) (480) := checkTiles_sound tl26 _ _ _ _ ck26
private theorem ex27 : Excluded (5694334480348652) (5715034150135954) (480) (512) := checkTiles_sound tl27 _ _ _ _ ck27
private theorem ex28 : Excluded (5715034150135954) (5756433489710558) (256) (384) := checkTiles_sound tl28 _ _ _ _ ck28
private theorem ex29 : Excluded (5715034150135954) (5756433489710558) (384) (512) := checkTiles_sound tl29 _ _ _ _ ck29
private theorem ex30 : Excluded (5756433489710558) (5839232168859764) (256) (512) := checkTiles_sound tl30 _ _ _ _ ck30
private theorem ex31 : Excluded (5839232168859764) (6004829527158177) (0) (128) := checkTiles_sound tl31 _ _ _ _ ck31
private theorem ex32 : Excluded (5839232168859764) (6004829527158177) (128) (256) := checkTiles_sound tl32 _ _ _ _ ck32
private theorem ex33 : Excluded (5839232168859764) (6004829527158177) (256) (512) := checkTiles_sound tl33 _ _ _ _ ck33
private theorem ex34 : Excluded (5673634810561351) (5678809728008176) (512) (520) := checkTiles_sound tl34 _ _ _ _ ck34
private theorem ex35 : Excluded (5673634810561351) (5678809728008176) (520) (528) := checkTiles_sound tl35 _ _ _ _ ck35
private theorem ex36 : Excluded (5678809728008176) (5683984645455002) (512) (528) := checkTiles_sound tl36 _ _ _ _ ck36
private theorem ex37 : Excluded (5673634810561351) (5683984645455002) (528) (544) := checkTiles_sound tl37 _ _ _ _ ck37
private theorem ex38 : Excluded (5683984645455002) (5694334480348652) (512) (544) := checkTiles_sound tl38 _ _ _ _ ck38
private theorem ex39 : Excluded (5673634810561351) (5694334480348652) (544) (576) := checkTiles_sound tl39 _ _ _ _ ck39
private theorem ex40 : Excluded (5694334480348652) (5715034150135954) (512) (576) := checkTiles_sound tl40 _ _ _ _ ck40
private theorem ex41 : Excluded (5715034150135954) (5756433489710558) (512) (576) := checkTiles_sound tl41 _ _ _ _ ck41
private theorem ex42 : Excluded (5673634810561351) (5756433489710558) (576) (640) := checkTiles_sound tl42 _ _ _ _ ck42
private theorem ex43 : Excluded (5756433489710558) (5839232168859764) (512) (640) := checkTiles_sound tl43 _ _ _ _ ck43
private theorem ex44 : Excluded (5673634810561351) (5839232168859764) (640) (768) := checkTiles_sound tl44 _ _ _ _ ck44
private theorem ex45 : Excluded (5839232168859764) (6004829527158177) (512) (768) := checkTiles_sound tl45 _ _ _ _ ck45
private theorem ex46 : Excluded (5673634810561351) (6004829527158177) (768) (1024) := checkTiles_sound tl46 _ _ _ _ ck46

/-- The 513 cells tile `[0.6299, 0.66667] × [0, 1]`. -/
theorem high_rectangle : Excluded (5673634810561351) (6004829527158177) (0) (1024) :=
  ((((ex0.joinL (ex1.joinL (ex2.joinM ex3))).joinL (((ex4.joinL (ex5.joinL ((((((ex6.joinL (ex7.joinM ex8)).joinL ((ex9.joinM ex10).joinL ex11)).joinL ((ex12.joinL (ex13.joinL ex14)).joinL ((ex15.joinM ex16).joinL ex17))).joinM ((ex18.joinL ex19).joinL (ex20.joinL ex21))).joinM ((ex22.joinL ex23).joinL (ex24.joinL ex25))).joinM (ex26.joinL ex27)))).joinM (ex28.joinL ex29)).joinM ex30)).joinM ((ex31.joinL ex32).joinL ex33)).joinL ((((((((((((ex34.joinL ex35).joinM ex36).joinL ex37).joinM ex38).joinL ex39).joinM ex40).joinM ex41).joinL ex42).joinM ex43).joinL ex44).joinM ex45).joinL ex46))

end High

/-- Lower density endpoint of `high.cert`: the binary64 number written `0.6299`. It exceeds `6299/10000` by about
`1.5e-17`, so the exact statement starts here and not at `6299/10000`. -/
def mThmHLo : ℚ := 5673634810561351 / 9007199254740992

theorem mThmHLo_bounds : (6299 : ℚ) / 10000 < mThmHLo ∧ mThmHLo < 6299 / 10000 + 1 / 10 ^ 16 ∧ mThmHLo < 63 / 100 := by
  norm_num [mThmHLo]

/-- **Theorem H.** -/
theorem theorem_H {k : ℕ} (W : WeightedK4Free k) (hFail : W.FailsStrict (cExt : ℝ))
    (hLo : (mThmHLo : ℝ) ≤ W.density) : False := by
  have hT := W.density_le_turan
  have h0 := W.lam_nonneg
  have h1 := W.lam_le_one
  refine High.high_rectangle k W hFail (le_trans ?_ hLo) (hT.trans ?_) ?_ ?_
  · norm_num [mThmHLo]
  · norm_num
  · norm_num; exact h0
  · norm_num; exact h1

end DenseHalfK4Free
