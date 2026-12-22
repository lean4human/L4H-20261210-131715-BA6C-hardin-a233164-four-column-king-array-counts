import HardinA233164Split.Sat32

/-! The eleven initial rows, the next rows after the first six of them.

`seedTab b r` is the number of rows of kind `b` that can follow the initial
row `r`. The trureturing module `HardinA233164KingStrip` (1161e97e) checks the
rows after all initial rows in one kernel decision. Here each decision covers
one initial row and the 1024 next rows whose first colour lies in one pair
`{2k, 2k+1}`. -/

open scoped BigOperators
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233196Strip (good)

namespace HardinA233164Split

/-- Rows of kind `b` after each initial row, zero elsewhere. -/
def seedTab (b : Bool) (c : Row) : ℤ :=
  if c = ![0, 1, 0, 1] then (if b then 4 else 0)
  else if c = ![0, 1, 0, 2] then (if b then 0 else 8)
  else if c = ![0, 1, 0, 6] then (if b then 4 else 0)
  else if c = ![0, 1, 2, 0] then (if b then 0 else 0)
  else if c = ![0, 1, 2, 1] then (if b then 0 else 8)
  else if c = ![0, 1, 2, 3] then (if b then 0 else 16)
  else if c = ![0, 1, 2, 6] then (if b then 0 else 8)
  else if c = ![0, 1, 2, 7] then (if b then 0 else 0)
  else if c = ![0, 1, 7, 1] then (if b then 4 else 0)
  else if c = ![0, 1, 7, 2] then (if b then 0 else 8)
  else if c = ![0, 1, 7, 6] then (if b then 4 else 0)
  else 0

theorem seed_0_1_0_1_0 : seedOk ![0, 1, 0, 1] 0 ∧ seedOk ![0, 1, 0, 1] 1 ∧
    seedSum true ![0, 1, 0, 1] 0 + seedSum true ![0, 1, 0, 1] 1 = 0 ∧
    seedSum false ![0, 1, 0, 1] 0 + seedSum false ![0, 1, 0, 1] 1 = 0 := by
  decide +kernel

theorem seed_0_1_0_1_1 : seedOk ![0, 1, 0, 1] 2 ∧ seedOk ![0, 1, 0, 1] 3 ∧
    seedSum true ![0, 1, 0, 1] 2 + seedSum true ![0, 1, 0, 1] 3 = 4 ∧
    seedSum false ![0, 1, 0, 1] 2 + seedSum false ![0, 1, 0, 1] 3 = 0 := by
  decide +kernel

theorem seed_0_1_0_1_2 : seedOk ![0, 1, 0, 1] 4 ∧ seedOk ![0, 1, 0, 1] 5 ∧
    seedSum true ![0, 1, 0, 1] 4 + seedSum true ![0, 1, 0, 1] 5 = 0 ∧
    seedSum false ![0, 1, 0, 1] 4 + seedSum false ![0, 1, 0, 1] 5 = 0 := by
  decide +kernel

theorem seed_0_1_0_1_3 : seedOk ![0, 1, 0, 1] 6 ∧ seedOk ![0, 1, 0, 1] 7 ∧
    seedSum true ![0, 1, 0, 1] 6 + seedSum true ![0, 1, 0, 1] 7 = 0 ∧
    seedSum false ![0, 1, 0, 1] 6 + seedSum false ![0, 1, 0, 1] 7 = 0 := by
  decide +kernel

theorem seed_0_1_0_1 : seedCert ![0, 1, 0, 1] (seedTab true ![0, 1, 0, 1]) (seedTab false ![0, 1, 0, 1]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_0_1_0 seed_0_1_0_1_1 seed_0_1_0_1_2
    seed_0_1_0_1_3 (by decide) (by decide)

theorem seed_0_1_0_2_0 : seedOk ![0, 1, 0, 2] 0 ∧ seedOk ![0, 1, 0, 2] 1 ∧
    seedSum true ![0, 1, 0, 2] 0 + seedSum true ![0, 1, 0, 2] 1 = 0 ∧
    seedSum false ![0, 1, 0, 2] 0 + seedSum false ![0, 1, 0, 2] 1 = 0 := by
  decide +kernel

theorem seed_0_1_0_2_1 : seedOk ![0, 1, 0, 2] 2 ∧ seedOk ![0, 1, 0, 2] 3 ∧
    seedSum true ![0, 1, 0, 2] 2 + seedSum true ![0, 1, 0, 2] 3 = 0 ∧
    seedSum false ![0, 1, 0, 2] 2 + seedSum false ![0, 1, 0, 2] 3 = 8 := by
  decide +kernel

theorem seed_0_1_0_2_2 : seedOk ![0, 1, 0, 2] 4 ∧ seedOk ![0, 1, 0, 2] 5 ∧
    seedSum true ![0, 1, 0, 2] 4 + seedSum true ![0, 1, 0, 2] 5 = 0 ∧
    seedSum false ![0, 1, 0, 2] 4 + seedSum false ![0, 1, 0, 2] 5 = 0 := by
  decide +kernel

theorem seed_0_1_0_2_3 : seedOk ![0, 1, 0, 2] 6 ∧ seedOk ![0, 1, 0, 2] 7 ∧
    seedSum true ![0, 1, 0, 2] 6 + seedSum true ![0, 1, 0, 2] 7 = 0 ∧
    seedSum false ![0, 1, 0, 2] 6 + seedSum false ![0, 1, 0, 2] 7 = 0 := by
  decide +kernel

theorem seed_0_1_0_2 : seedCert ![0, 1, 0, 2] (seedTab true ![0, 1, 0, 2]) (seedTab false ![0, 1, 0, 2]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_0_2_0 seed_0_1_0_2_1 seed_0_1_0_2_2
    seed_0_1_0_2_3 (by decide) (by decide)

theorem seed_0_1_0_6_0 : seedOk ![0, 1, 0, 6] 0 ∧ seedOk ![0, 1, 0, 6] 1 ∧
    seedSum true ![0, 1, 0, 6] 0 + seedSum true ![0, 1, 0, 6] 1 = 0 ∧
    seedSum false ![0, 1, 0, 6] 0 + seedSum false ![0, 1, 0, 6] 1 = 0 := by
  decide +kernel

theorem seed_0_1_0_6_1 : seedOk ![0, 1, 0, 6] 2 ∧ seedOk ![0, 1, 0, 6] 3 ∧
    seedSum true ![0, 1, 0, 6] 2 + seedSum true ![0, 1, 0, 6] 3 = 4 ∧
    seedSum false ![0, 1, 0, 6] 2 + seedSum false ![0, 1, 0, 6] 3 = 0 := by
  decide +kernel

theorem seed_0_1_0_6_2 : seedOk ![0, 1, 0, 6] 4 ∧ seedOk ![0, 1, 0, 6] 5 ∧
    seedSum true ![0, 1, 0, 6] 4 + seedSum true ![0, 1, 0, 6] 5 = 0 ∧
    seedSum false ![0, 1, 0, 6] 4 + seedSum false ![0, 1, 0, 6] 5 = 0 := by
  decide +kernel

theorem seed_0_1_0_6_3 : seedOk ![0, 1, 0, 6] 6 ∧ seedOk ![0, 1, 0, 6] 7 ∧
    seedSum true ![0, 1, 0, 6] 6 + seedSum true ![0, 1, 0, 6] 7 = 0 ∧
    seedSum false ![0, 1, 0, 6] 6 + seedSum false ![0, 1, 0, 6] 7 = 0 := by
  decide +kernel

theorem seed_0_1_0_6 : seedCert ![0, 1, 0, 6] (seedTab true ![0, 1, 0, 6]) (seedTab false ![0, 1, 0, 6]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_0_6_0 seed_0_1_0_6_1 seed_0_1_0_6_2
    seed_0_1_0_6_3 (by decide) (by decide)

theorem seed_0_1_2_0_0 : seedOk ![0, 1, 2, 0] 0 ∧ seedOk ![0, 1, 2, 0] 1 ∧
    seedSum true ![0, 1, 2, 0] 0 + seedSum true ![0, 1, 2, 0] 1 = 0 ∧
    seedSum false ![0, 1, 2, 0] 0 + seedSum false ![0, 1, 2, 0] 1 = 0 := by
  decide +kernel

theorem seed_0_1_2_0_1 : seedOk ![0, 1, 2, 0] 2 ∧ seedOk ![0, 1, 2, 0] 3 ∧
    seedSum true ![0, 1, 2, 0] 2 + seedSum true ![0, 1, 2, 0] 3 = 0 ∧
    seedSum false ![0, 1, 2, 0] 2 + seedSum false ![0, 1, 2, 0] 3 = 0 := by
  decide +kernel

theorem seed_0_1_2_0_2 : seedOk ![0, 1, 2, 0] 4 ∧ seedOk ![0, 1, 2, 0] 5 ∧
    seedSum true ![0, 1, 2, 0] 4 + seedSum true ![0, 1, 2, 0] 5 = 0 ∧
    seedSum false ![0, 1, 2, 0] 4 + seedSum false ![0, 1, 2, 0] 5 = 0 := by
  decide +kernel

theorem seed_0_1_2_0_3 : seedOk ![0, 1, 2, 0] 6 ∧ seedOk ![0, 1, 2, 0] 7 ∧
    seedSum true ![0, 1, 2, 0] 6 + seedSum true ![0, 1, 2, 0] 7 = 0 ∧
    seedSum false ![0, 1, 2, 0] 6 + seedSum false ![0, 1, 2, 0] 7 = 0 := by
  decide +kernel

theorem seed_0_1_2_0 : seedCert ![0, 1, 2, 0] (seedTab true ![0, 1, 2, 0]) (seedTab false ![0, 1, 2, 0]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_2_0_0 seed_0_1_2_0_1 seed_0_1_2_0_2
    seed_0_1_2_0_3 (by decide) (by decide)

theorem seed_0_1_2_1_0 : seedOk ![0, 1, 2, 1] 0 ∧ seedOk ![0, 1, 2, 1] 1 ∧
    seedSum true ![0, 1, 2, 1] 0 + seedSum true ![0, 1, 2, 1] 1 = 0 ∧
    seedSum false ![0, 1, 2, 1] 0 + seedSum false ![0, 1, 2, 1] 1 = 0 := by
  decide +kernel

theorem seed_0_1_2_1_1 : seedOk ![0, 1, 2, 1] 2 ∧ seedOk ![0, 1, 2, 1] 3 ∧
    seedSum true ![0, 1, 2, 1] 2 + seedSum true ![0, 1, 2, 1] 3 = 0 ∧
    seedSum false ![0, 1, 2, 1] 2 + seedSum false ![0, 1, 2, 1] 3 = 4 := by
  decide +kernel

theorem seed_0_1_2_1_2 : seedOk ![0, 1, 2, 1] 4 ∧ seedOk ![0, 1, 2, 1] 5 ∧
    seedSum true ![0, 1, 2, 1] 4 + seedSum true ![0, 1, 2, 1] 5 = 0 ∧
    seedSum false ![0, 1, 2, 1] 4 + seedSum false ![0, 1, 2, 1] 5 = 4 := by
  decide +kernel

theorem seed_0_1_2_1_3 : seedOk ![0, 1, 2, 1] 6 ∧ seedOk ![0, 1, 2, 1] 7 ∧
    seedSum true ![0, 1, 2, 1] 6 + seedSum true ![0, 1, 2, 1] 7 = 0 ∧
    seedSum false ![0, 1, 2, 1] 6 + seedSum false ![0, 1, 2, 1] 7 = 0 := by
  decide +kernel

theorem seed_0_1_2_1 : seedCert ![0, 1, 2, 1] (seedTab true ![0, 1, 2, 1]) (seedTab false ![0, 1, 2, 1]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_2_1_0 seed_0_1_2_1_1 seed_0_1_2_1_2
    seed_0_1_2_1_3 (by decide) (by decide)

theorem seed_0_1_2_3_0 : seedOk ![0, 1, 2, 3] 0 ∧ seedOk ![0, 1, 2, 3] 1 ∧
    seedSum true ![0, 1, 2, 3] 0 + seedSum true ![0, 1, 2, 3] 1 = 0 ∧
    seedSum false ![0, 1, 2, 3] 0 + seedSum false ![0, 1, 2, 3] 1 = 0 := by
  decide +kernel

theorem seed_0_1_2_3_1 : seedOk ![0, 1, 2, 3] 2 ∧ seedOk ![0, 1, 2, 3] 3 ∧
    seedSum true ![0, 1, 2, 3] 2 + seedSum true ![0, 1, 2, 3] 3 = 0 ∧
    seedSum false ![0, 1, 2, 3] 2 + seedSum false ![0, 1, 2, 3] 3 = 8 := by
  decide +kernel

theorem seed_0_1_2_3_2 : seedOk ![0, 1, 2, 3] 4 ∧ seedOk ![0, 1, 2, 3] 5 ∧
    seedSum true ![0, 1, 2, 3] 4 + seedSum true ![0, 1, 2, 3] 5 = 0 ∧
    seedSum false ![0, 1, 2, 3] 4 + seedSum false ![0, 1, 2, 3] 5 = 8 := by
  decide +kernel

theorem seed_0_1_2_3_3 : seedOk ![0, 1, 2, 3] 6 ∧ seedOk ![0, 1, 2, 3] 7 ∧
    seedSum true ![0, 1, 2, 3] 6 + seedSum true ![0, 1, 2, 3] 7 = 0 ∧
    seedSum false ![0, 1, 2, 3] 6 + seedSum false ![0, 1, 2, 3] 7 = 0 := by
  decide +kernel

theorem seed_0_1_2_3 : seedCert ![0, 1, 2, 3] (seedTab true ![0, 1, 2, 3]) (seedTab false ![0, 1, 2, 3]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_2_3_0 seed_0_1_2_3_1 seed_0_1_2_3_2
    seed_0_1_2_3_3 (by decide) (by decide)

end HardinA233164Split
