import HardinA233164Split.Sat21

/-! Saturated boundaries that start with the pair classes 2 and 3.

The trureturing module `HardinA233164KingStrip` (1161e97e) checks every proper
boundary with one kernel decision over all 4096 rows. Here each decision covers
the 1024 rows whose first colour lies in one pair `{2k, 2k+1}`. -/

namespace HardinA233164Split

theorem sat_2_3_0_1_0 : satOk ![2, 3, 0, 1] 0 ∧ satOk ![2, 3, 0, 1] 1 ∧
    satSum ![2, 3, 0, 1] 0 + satSum ![2, 3, 0, 1] 1 = 8 := by
  decide +kernel

theorem sat_2_3_0_1_1 : satOk ![2, 3, 0, 1] 2 ∧ satOk ![2, 3, 0, 1] 3 ∧
    satSum ![2, 3, 0, 1] 2 + satSum ![2, 3, 0, 1] 3 = 0 := by
  decide +kernel

theorem sat_2_3_0_1_2 : satOk ![2, 3, 0, 1] 4 ∧ satOk ![2, 3, 0, 1] 5 ∧
    satSum ![2, 3, 0, 1] 4 + satSum ![2, 3, 0, 1] 5 = 0 := by
  decide +kernel

theorem sat_2_3_0_1_3 : satOk ![2, 3, 0, 1] 6 ∧ satOk ![2, 3, 0, 1] 7 ∧
    satSum ![2, 3, 0, 1] 6 + satSum ![2, 3, 0, 1] 7 = 8 := by
  decide +kernel

theorem sat_2_3_0_3_0 : satOk ![2, 3, 0, 3] 0 ∧ satOk ![2, 3, 0, 3] 1 ∧
    satSum ![2, 3, 0, 3] 0 + satSum ![2, 3, 0, 3] 1 = 8 := by
  decide +kernel

theorem sat_2_3_0_3_1 : satOk ![2, 3, 0, 3] 2 ∧ satOk ![2, 3, 0, 3] 3 ∧
    satSum ![2, 3, 0, 3] 2 + satSum ![2, 3, 0, 3] 3 = 0 := by
  decide +kernel

theorem sat_2_3_0_3_2 : satOk ![2, 3, 0, 3] 4 ∧ satOk ![2, 3, 0, 3] 5 ∧
    satSum ![2, 3, 0, 3] 4 + satSum ![2, 3, 0, 3] 5 = 0 := by
  decide +kernel

theorem sat_2_3_0_3_3 : satOk ![2, 3, 0, 3] 6 ∧ satOk ![2, 3, 0, 3] 7 ∧
    satSum ![2, 3, 0, 3] 6 + satSum ![2, 3, 0, 3] 7 = 8 := by
  decide +kernel

theorem sat_2_3_1_0_0 : satOk ![2, 3, 1, 0] 0 ∧ satOk ![2, 3, 1, 0] 1 ∧
    satSum ![2, 3, 1, 0] 0 + satSum ![2, 3, 1, 0] 1 = 8 := by
  decide +kernel

theorem sat_2_3_1_0_1 : satOk ![2, 3, 1, 0] 2 ∧ satOk ![2, 3, 1, 0] 3 ∧
    satSum ![2, 3, 1, 0] 2 + satSum ![2, 3, 1, 0] 3 = 0 := by
  decide +kernel

theorem sat_2_3_1_0_2 : satOk ![2, 3, 1, 0] 4 ∧ satOk ![2, 3, 1, 0] 5 ∧
    satSum ![2, 3, 1, 0] 4 + satSum ![2, 3, 1, 0] 5 = 0 := by
  decide +kernel

theorem sat_2_3_1_0_3 : satOk ![2, 3, 1, 0] 6 ∧ satOk ![2, 3, 1, 0] 7 ∧
    satSum ![2, 3, 1, 0] 6 + satSum ![2, 3, 1, 0] 7 = 8 := by
  decide +kernel

theorem sat_2_3_1_3_0 : satOk ![2, 3, 1, 3] 0 ∧ satOk ![2, 3, 1, 3] 1 ∧
    satSum ![2, 3, 1, 3] 0 + satSum ![2, 3, 1, 3] 1 = 8 := by
  decide +kernel

theorem sat_2_3_1_3_1 : satOk ![2, 3, 1, 3] 2 ∧ satOk ![2, 3, 1, 3] 3 ∧
    satSum ![2, 3, 1, 3] 2 + satSum ![2, 3, 1, 3] 3 = 0 := by
  decide +kernel

theorem sat_2_3_1_3_2 : satOk ![2, 3, 1, 3] 4 ∧ satOk ![2, 3, 1, 3] 5 ∧
    satSum ![2, 3, 1, 3] 4 + satSum ![2, 3, 1, 3] 5 = 0 := by
  decide +kernel

theorem sat_2_3_1_3_3 : satOk ![2, 3, 1, 3] 6 ∧ satOk ![2, 3, 1, 3] 7 ∧
    satSum ![2, 3, 1, 3] 6 + satSum ![2, 3, 1, 3] 7 = 8 := by
  decide +kernel

theorem sat_2_3_2_0_0 : satOk ![2, 3, 2, 0] 0 ∧ satOk ![2, 3, 2, 0] 1 ∧
    satSum ![2, 3, 2, 0] 0 + satSum ![2, 3, 2, 0] 1 = 8 := by
  decide +kernel

theorem sat_2_3_2_0_1 : satOk ![2, 3, 2, 0] 2 ∧ satOk ![2, 3, 2, 0] 3 ∧
    satSum ![2, 3, 2, 0] 2 + satSum ![2, 3, 2, 0] 3 = 0 := by
  decide +kernel

theorem sat_2_3_2_0_2 : satOk ![2, 3, 2, 0] 4 ∧ satOk ![2, 3, 2, 0] 5 ∧
    satSum ![2, 3, 2, 0] 4 + satSum ![2, 3, 2, 0] 5 = 0 := by
  decide +kernel

theorem sat_2_3_2_0_3 : satOk ![2, 3, 2, 0] 6 ∧ satOk ![2, 3, 2, 0] 7 ∧
    satSum ![2, 3, 2, 0] 6 + satSum ![2, 3, 2, 0] 7 = 8 := by
  decide +kernel

theorem sat_2_3_2_1_0 : satOk ![2, 3, 2, 1] 0 ∧ satOk ![2, 3, 2, 1] 1 ∧
    satSum ![2, 3, 2, 1] 0 + satSum ![2, 3, 2, 1] 1 = 8 := by
  decide +kernel

theorem sat_2_3_2_1_1 : satOk ![2, 3, 2, 1] 2 ∧ satOk ![2, 3, 2, 1] 3 ∧
    satSum ![2, 3, 2, 1] 2 + satSum ![2, 3, 2, 1] 3 = 0 := by
  decide +kernel

theorem sat_2_3_2_1_2 : satOk ![2, 3, 2, 1] 4 ∧ satOk ![2, 3, 2, 1] 5 ∧
    satSum ![2, 3, 2, 1] 4 + satSum ![2, 3, 2, 1] 5 = 0 := by
  decide +kernel

theorem sat_2_3_2_1_3 : satOk ![2, 3, 2, 1] 6 ∧ satOk ![2, 3, 2, 1] 7 ∧
    satSum ![2, 3, 2, 1] 6 + satSum ![2, 3, 2, 1] 7 = 8 := by
  decide +kernel

theorem sat_2_3_2_3_0 : satOk ![2, 3, 2, 3] 0 ∧ satOk ![2, 3, 2, 3] 1 ∧
    satSum ![2, 3, 2, 3] 0 + satSum ![2, 3, 2, 3] 1 = 16 := by
  decide +kernel

theorem sat_2_3_2_3_1 : satOk ![2, 3, 2, 3] 2 ∧ satOk ![2, 3, 2, 3] 3 ∧
    satSum ![2, 3, 2, 3] 2 + satSum ![2, 3, 2, 3] 3 = 0 := by
  decide +kernel

theorem sat_2_3_2_3_2 : satOk ![2, 3, 2, 3] 4 ∧ satOk ![2, 3, 2, 3] 5 ∧
    satSum ![2, 3, 2, 3] 4 + satSum ![2, 3, 2, 3] 5 = 0 := by
  decide +kernel

theorem sat_2_3_2_3_3 : satOk ![2, 3, 2, 3] 6 ∧ satOk ![2, 3, 2, 3] 7 ∧
    satSum ![2, 3, 2, 3] 6 + satSum ![2, 3, 2, 3] 7 = 16 := by
  decide +kernel

theorem sat_2_3 : ∀ c d : Fin 4, proper ![2, 3, c, d] → satCert ![2, 3, c, d] := by
  intro c d
  fin_cases c <;> fin_cases d
  exacts [fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_2_3_0_1_0 sat_2_3_0_1_1 sat_2_3_0_1_2
      sat_2_3_0_1_3 (by decide),
    fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_2_3_0_3_0 sat_2_3_0_3_1 sat_2_3_0_3_2
      sat_2_3_0_3_3 (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_2_3_1_0_0 sat_2_3_1_0_1 sat_2_3_1_0_2
      sat_2_3_1_0_3 (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_2_3_1_3_0 sat_2_3_1_3_1 sat_2_3_1_3_2
      sat_2_3_1_3_3 (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_2_3_2_0_0 sat_2_3_2_0_1 sat_2_3_2_0_2
      sat_2_3_2_0_3 (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_2_3_2_1_0 sat_2_3_2_1_1 sat_2_3_2_1_2
      sat_2_3_2_1_3 (by decide),
    fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_2_3_2_3_0 sat_2_3_2_3_1 sat_2_3_2_3_2
      sat_2_3_2_3_3 (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide)]

end HardinA233164Split
