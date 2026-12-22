import HardinA233164Split.Seeds0

/-! The next rows after the last five initial rows, and the facts about all
4096 first rows. Those use only the initial-row test and `seedTab`. -/

open scoped BigOperators
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233196Strip (good)

namespace HardinA233164Split

theorem seed_0_1_2_6_0 : seedOk ![0, 1, 2, 6] 0 ∧ seedOk ![0, 1, 2, 6] 1 ∧
    seedSum true ![0, 1, 2, 6] 0 + seedSum true ![0, 1, 2, 6] 1 = 0 ∧
    seedSum false ![0, 1, 2, 6] 0 + seedSum false ![0, 1, 2, 6] 1 = 0 := by
  decide +kernel

theorem seed_0_1_2_6_1 : seedOk ![0, 1, 2, 6] 2 ∧ seedOk ![0, 1, 2, 6] 3 ∧
    seedSum true ![0, 1, 2, 6] 2 + seedSum true ![0, 1, 2, 6] 3 = 0 ∧
    seedSum false ![0, 1, 2, 6] 2 + seedSum false ![0, 1, 2, 6] 3 = 4 := by
  decide +kernel

theorem seed_0_1_2_6_2 : seedOk ![0, 1, 2, 6] 4 ∧ seedOk ![0, 1, 2, 6] 5 ∧
    seedSum true ![0, 1, 2, 6] 4 + seedSum true ![0, 1, 2, 6] 5 = 0 ∧
    seedSum false ![0, 1, 2, 6] 4 + seedSum false ![0, 1, 2, 6] 5 = 4 := by
  decide +kernel

theorem seed_0_1_2_6_3 : seedOk ![0, 1, 2, 6] 6 ∧ seedOk ![0, 1, 2, 6] 7 ∧
    seedSum true ![0, 1, 2, 6] 6 + seedSum true ![0, 1, 2, 6] 7 = 0 ∧
    seedSum false ![0, 1, 2, 6] 6 + seedSum false ![0, 1, 2, 6] 7 = 0 := by
  decide +kernel

theorem seed_0_1_2_6 : seedCert ![0, 1, 2, 6] (seedTab true ![0, 1, 2, 6]) (seedTab false ![0, 1, 2, 6]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_2_6_0 seed_0_1_2_6_1 seed_0_1_2_6_2
    seed_0_1_2_6_3 (by decide) (by decide)

theorem seed_0_1_2_7_0 : seedOk ![0, 1, 2, 7] 0 ∧ seedOk ![0, 1, 2, 7] 1 ∧
    seedSum true ![0, 1, 2, 7] 0 + seedSum true ![0, 1, 2, 7] 1 = 0 ∧
    seedSum false ![0, 1, 2, 7] 0 + seedSum false ![0, 1, 2, 7] 1 = 0 := by
  decide +kernel

theorem seed_0_1_2_7_1 : seedOk ![0, 1, 2, 7] 2 ∧ seedOk ![0, 1, 2, 7] 3 ∧
    seedSum true ![0, 1, 2, 7] 2 + seedSum true ![0, 1, 2, 7] 3 = 0 ∧
    seedSum false ![0, 1, 2, 7] 2 + seedSum false ![0, 1, 2, 7] 3 = 0 := by
  decide +kernel

theorem seed_0_1_2_7_2 : seedOk ![0, 1, 2, 7] 4 ∧ seedOk ![0, 1, 2, 7] 5 ∧
    seedSum true ![0, 1, 2, 7] 4 + seedSum true ![0, 1, 2, 7] 5 = 0 ∧
    seedSum false ![0, 1, 2, 7] 4 + seedSum false ![0, 1, 2, 7] 5 = 0 := by
  decide +kernel

theorem seed_0_1_2_7_3 : seedOk ![0, 1, 2, 7] 6 ∧ seedOk ![0, 1, 2, 7] 7 ∧
    seedSum true ![0, 1, 2, 7] 6 + seedSum true ![0, 1, 2, 7] 7 = 0 ∧
    seedSum false ![0, 1, 2, 7] 6 + seedSum false ![0, 1, 2, 7] 7 = 0 := by
  decide +kernel

theorem seed_0_1_2_7 : seedCert ![0, 1, 2, 7] (seedTab true ![0, 1, 2, 7]) (seedTab false ![0, 1, 2, 7]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_2_7_0 seed_0_1_2_7_1 seed_0_1_2_7_2
    seed_0_1_2_7_3 (by decide) (by decide)

theorem seed_0_1_7_1_0 : seedOk ![0, 1, 7, 1] 0 ∧ seedOk ![0, 1, 7, 1] 1 ∧
    seedSum true ![0, 1, 7, 1] 0 + seedSum true ![0, 1, 7, 1] 1 = 0 ∧
    seedSum false ![0, 1, 7, 1] 0 + seedSum false ![0, 1, 7, 1] 1 = 0 := by
  decide +kernel

theorem seed_0_1_7_1_1 : seedOk ![0, 1, 7, 1] 2 ∧ seedOk ![0, 1, 7, 1] 3 ∧
    seedSum true ![0, 1, 7, 1] 2 + seedSum true ![0, 1, 7, 1] 3 = 4 ∧
    seedSum false ![0, 1, 7, 1] 2 + seedSum false ![0, 1, 7, 1] 3 = 0 := by
  decide +kernel

theorem seed_0_1_7_1_2 : seedOk ![0, 1, 7, 1] 4 ∧ seedOk ![0, 1, 7, 1] 5 ∧
    seedSum true ![0, 1, 7, 1] 4 + seedSum true ![0, 1, 7, 1] 5 = 0 ∧
    seedSum false ![0, 1, 7, 1] 4 + seedSum false ![0, 1, 7, 1] 5 = 0 := by
  decide +kernel

theorem seed_0_1_7_1_3 : seedOk ![0, 1, 7, 1] 6 ∧ seedOk ![0, 1, 7, 1] 7 ∧
    seedSum true ![0, 1, 7, 1] 6 + seedSum true ![0, 1, 7, 1] 7 = 0 ∧
    seedSum false ![0, 1, 7, 1] 6 + seedSum false ![0, 1, 7, 1] 7 = 0 := by
  decide +kernel

theorem seed_0_1_7_1 : seedCert ![0, 1, 7, 1] (seedTab true ![0, 1, 7, 1]) (seedTab false ![0, 1, 7, 1]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_7_1_0 seed_0_1_7_1_1 seed_0_1_7_1_2
    seed_0_1_7_1_3 (by decide) (by decide)

theorem seed_0_1_7_2_0 : seedOk ![0, 1, 7, 2] 0 ∧ seedOk ![0, 1, 7, 2] 1 ∧
    seedSum true ![0, 1, 7, 2] 0 + seedSum true ![0, 1, 7, 2] 1 = 0 ∧
    seedSum false ![0, 1, 7, 2] 0 + seedSum false ![0, 1, 7, 2] 1 = 0 := by
  decide +kernel

theorem seed_0_1_7_2_1 : seedOk ![0, 1, 7, 2] 2 ∧ seedOk ![0, 1, 7, 2] 3 ∧
    seedSum true ![0, 1, 7, 2] 2 + seedSum true ![0, 1, 7, 2] 3 = 0 ∧
    seedSum false ![0, 1, 7, 2] 2 + seedSum false ![0, 1, 7, 2] 3 = 8 := by
  decide +kernel

theorem seed_0_1_7_2_2 : seedOk ![0, 1, 7, 2] 4 ∧ seedOk ![0, 1, 7, 2] 5 ∧
    seedSum true ![0, 1, 7, 2] 4 + seedSum true ![0, 1, 7, 2] 5 = 0 ∧
    seedSum false ![0, 1, 7, 2] 4 + seedSum false ![0, 1, 7, 2] 5 = 0 := by
  decide +kernel

theorem seed_0_1_7_2_3 : seedOk ![0, 1, 7, 2] 6 ∧ seedOk ![0, 1, 7, 2] 7 ∧
    seedSum true ![0, 1, 7, 2] 6 + seedSum true ![0, 1, 7, 2] 7 = 0 ∧
    seedSum false ![0, 1, 7, 2] 6 + seedSum false ![0, 1, 7, 2] 7 = 0 := by
  decide +kernel

theorem seed_0_1_7_2 : seedCert ![0, 1, 7, 2] (seedTab true ![0, 1, 7, 2]) (seedTab false ![0, 1, 7, 2]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_7_2_0 seed_0_1_7_2_1 seed_0_1_7_2_2
    seed_0_1_7_2_3 (by decide) (by decide)

theorem seed_0_1_7_6_0 : seedOk ![0, 1, 7, 6] 0 ∧ seedOk ![0, 1, 7, 6] 1 ∧
    seedSum true ![0, 1, 7, 6] 0 + seedSum true ![0, 1, 7, 6] 1 = 0 ∧
    seedSum false ![0, 1, 7, 6] 0 + seedSum false ![0, 1, 7, 6] 1 = 0 := by
  decide +kernel

theorem seed_0_1_7_6_1 : seedOk ![0, 1, 7, 6] 2 ∧ seedOk ![0, 1, 7, 6] 3 ∧
    seedSum true ![0, 1, 7, 6] 2 + seedSum true ![0, 1, 7, 6] 3 = 4 ∧
    seedSum false ![0, 1, 7, 6] 2 + seedSum false ![0, 1, 7, 6] 3 = 0 := by
  decide +kernel

theorem seed_0_1_7_6_2 : seedOk ![0, 1, 7, 6] 4 ∧ seedOk ![0, 1, 7, 6] 5 ∧
    seedSum true ![0, 1, 7, 6] 4 + seedSum true ![0, 1, 7, 6] 5 = 0 ∧
    seedSum false ![0, 1, 7, 6] 4 + seedSum false ![0, 1, 7, 6] 5 = 0 := by
  decide +kernel

theorem seed_0_1_7_6_3 : seedOk ![0, 1, 7, 6] 6 ∧ seedOk ![0, 1, 7, 6] 7 ∧
    seedSum true ![0, 1, 7, 6] 6 + seedSum true ![0, 1, 7, 6] 7 = 0 ∧
    seedSum false ![0, 1, 7, 6] 6 + seedSum false ![0, 1, 7, 6] 7 = 0 := by
  decide +kernel

theorem seed_0_1_7_6 : seedCert ![0, 1, 7, 6] (seedTab true ![0, 1, 7, 6]) (seedTab false ![0, 1, 7, 6]) :=
  seed_of_pairs _ _ _ _ _ _ _ _ _ _ _ seed_0_1_7_6_0 seed_0_1_7_6_1 seed_0_1_7_6_2
    seed_0_1_7_6_3 (by decide) (by decide)

/-- What the total over first rows adds up: the weight `w` at initial rows. -/
def seedCnt (w : Row → ℤ) (c : Row) : ℤ :=
  if c 0 = 0 ∧ rowLegal c ∧ good (false, false, false) c then w c else 0

theorem initial_rows : ∀ x0 x1 x2 x3 : Fin 8, initial ![x0, x1, x2, x3] →
    ![x0, x1, x2, x3] = ![0, 1, 0, 1] ∨ ![x0, x1, x2, x3] = ![0, 1, 0, 2] ∨ ![x0, x1, x2, x3] = ![0, 1, 0, 6] ∨
    ![x0, x1, x2, x3] = ![0, 1, 2, 0] ∨ ![x0, x1, x2, x3] = ![0, 1, 2, 1] ∨ ![x0, x1, x2, x3] = ![0, 1, 2, 3] ∨
    ![x0, x1, x2, x3] = ![0, 1, 2, 6] ∨ ![x0, x1, x2, x3] = ![0, 1, 2, 7] ∨ ![x0, x1, x2, x3] = ![0, 1, 7, 1] ∨
    ![x0, x1, x2, x3] = ![0, 1, 7, 2] ∨ ![x0, x1, x2, x3] = ![0, 1, 7, 6] := by
  decide +kernel

theorem initial_count : ∑ x0 : Fin 8, ∑ x1 : Fin 8, ∑ x2 : Fin 8, ∑ x3 : Fin 8,
    seedCnt (fun _ => 1) ![x0, x1, x2, x3] = 11 := by
  decide +kernel

theorem seed_total_true : ∑ x0 : Fin 8, ∑ x1 : Fin 8, ∑ x2 : Fin 8, ∑ x3 : Fin 8,
    seedCnt (seedTab true) ![x0, x1, x2, x3] = 16 := by
  decide +kernel

theorem seed_total_false : ∑ x0 : Fin 8, ∑ x1 : Fin 8, ∑ x2 : Fin 8, ∑ x3 : Fin 8,
    seedCnt (seedTab false) ![x0, x1, x2, x3] = 48 := by
  decide +kernel

end HardinA233164Split
