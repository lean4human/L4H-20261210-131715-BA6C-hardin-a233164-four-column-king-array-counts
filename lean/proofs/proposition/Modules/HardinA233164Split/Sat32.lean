import HardinA233164Split.Sat31

/-! Saturated boundaries that start with the pair classes 3 and 2.

The trureturing module `HardinA233164KingStrip` (1161e97e) checks every proper
boundary with one kernel decision over all 4096 rows. Here each decision covers
the 1024 rows whose first colour lies in one pair `{2k, 2k+1}`. -/

namespace HardinA233164Split

theorem sat_3_2_0_1_0 : satOk ![3, 2, 0, 1] 0 ∧ satOk ![3, 2, 0, 1] 1 ∧
    satSum ![3, 2, 0, 1] 0 + satSum ![3, 2, 0, 1] 1 = 8 := by
  decide +kernel

theorem sat_3_2_0_1_1 : satOk ![3, 2, 0, 1] 2 ∧ satOk ![3, 2, 0, 1] 3 ∧
    satSum ![3, 2, 0, 1] 2 + satSum ![3, 2, 0, 1] 3 = 0 := by
  decide +kernel

theorem sat_3_2_0_1_2 : satOk ![3, 2, 0, 1] 4 ∧ satOk ![3, 2, 0, 1] 5 ∧
    satSum ![3, 2, 0, 1] 4 + satSum ![3, 2, 0, 1] 5 = 0 := by
  decide +kernel

theorem sat_3_2_0_1_3 : satOk ![3, 2, 0, 1] 6 ∧ satOk ![3, 2, 0, 1] 7 ∧
    satSum ![3, 2, 0, 1] 6 + satSum ![3, 2, 0, 1] 7 = 8 := by
  decide +kernel

theorem sat_3_2_0_2_0 : satOk ![3, 2, 0, 2] 0 ∧ satOk ![3, 2, 0, 2] 1 ∧
    satSum ![3, 2, 0, 2] 0 + satSum ![3, 2, 0, 2] 1 = 8 := by
  decide +kernel

theorem sat_3_2_0_2_1 : satOk ![3, 2, 0, 2] 2 ∧ satOk ![3, 2, 0, 2] 3 ∧
    satSum ![3, 2, 0, 2] 2 + satSum ![3, 2, 0, 2] 3 = 0 := by
  decide +kernel

theorem sat_3_2_0_2_2 : satOk ![3, 2, 0, 2] 4 ∧ satOk ![3, 2, 0, 2] 5 ∧
    satSum ![3, 2, 0, 2] 4 + satSum ![3, 2, 0, 2] 5 = 0 := by
  decide +kernel

theorem sat_3_2_0_2_3 : satOk ![3, 2, 0, 2] 6 ∧ satOk ![3, 2, 0, 2] 7 ∧
    satSum ![3, 2, 0, 2] 6 + satSum ![3, 2, 0, 2] 7 = 8 := by
  decide +kernel

theorem sat_3_2_1_0_0 : satOk ![3, 2, 1, 0] 0 ∧ satOk ![3, 2, 1, 0] 1 ∧
    satSum ![3, 2, 1, 0] 0 + satSum ![3, 2, 1, 0] 1 = 8 := by
  decide +kernel

theorem sat_3_2_1_0_1 : satOk ![3, 2, 1, 0] 2 ∧ satOk ![3, 2, 1, 0] 3 ∧
    satSum ![3, 2, 1, 0] 2 + satSum ![3, 2, 1, 0] 3 = 0 := by
  decide +kernel

theorem sat_3_2_1_0_2 : satOk ![3, 2, 1, 0] 4 ∧ satOk ![3, 2, 1, 0] 5 ∧
    satSum ![3, 2, 1, 0] 4 + satSum ![3, 2, 1, 0] 5 = 0 := by
  decide +kernel

theorem sat_3_2_1_0_3 : satOk ![3, 2, 1, 0] 6 ∧ satOk ![3, 2, 1, 0] 7 ∧
    satSum ![3, 2, 1, 0] 6 + satSum ![3, 2, 1, 0] 7 = 8 := by
  decide +kernel

theorem sat_3_2_1_2_0 : satOk ![3, 2, 1, 2] 0 ∧ satOk ![3, 2, 1, 2] 1 ∧
    satSum ![3, 2, 1, 2] 0 + satSum ![3, 2, 1, 2] 1 = 8 := by
  decide +kernel

theorem sat_3_2_1_2_1 : satOk ![3, 2, 1, 2] 2 ∧ satOk ![3, 2, 1, 2] 3 ∧
    satSum ![3, 2, 1, 2] 2 + satSum ![3, 2, 1, 2] 3 = 0 := by
  decide +kernel

theorem sat_3_2_1_2_2 : satOk ![3, 2, 1, 2] 4 ∧ satOk ![3, 2, 1, 2] 5 ∧
    satSum ![3, 2, 1, 2] 4 + satSum ![3, 2, 1, 2] 5 = 0 := by
  decide +kernel

theorem sat_3_2_1_2_3 : satOk ![3, 2, 1, 2] 6 ∧ satOk ![3, 2, 1, 2] 7 ∧
    satSum ![3, 2, 1, 2] 6 + satSum ![3, 2, 1, 2] 7 = 8 := by
  decide +kernel

theorem sat_3_2_3_0_0 : satOk ![3, 2, 3, 0] 0 ∧ satOk ![3, 2, 3, 0] 1 ∧
    satSum ![3, 2, 3, 0] 0 + satSum ![3, 2, 3, 0] 1 = 8 := by
  decide +kernel

theorem sat_3_2_3_0_1 : satOk ![3, 2, 3, 0] 2 ∧ satOk ![3, 2, 3, 0] 3 ∧
    satSum ![3, 2, 3, 0] 2 + satSum ![3, 2, 3, 0] 3 = 0 := by
  decide +kernel

theorem sat_3_2_3_0_2 : satOk ![3, 2, 3, 0] 4 ∧ satOk ![3, 2, 3, 0] 5 ∧
    satSum ![3, 2, 3, 0] 4 + satSum ![3, 2, 3, 0] 5 = 0 := by
  decide +kernel

theorem sat_3_2_3_0_3 : satOk ![3, 2, 3, 0] 6 ∧ satOk ![3, 2, 3, 0] 7 ∧
    satSum ![3, 2, 3, 0] 6 + satSum ![3, 2, 3, 0] 7 = 8 := by
  decide +kernel

theorem sat_3_2_3_1_0 : satOk ![3, 2, 3, 1] 0 ∧ satOk ![3, 2, 3, 1] 1 ∧
    satSum ![3, 2, 3, 1] 0 + satSum ![3, 2, 3, 1] 1 = 8 := by
  decide +kernel

theorem sat_3_2_3_1_1 : satOk ![3, 2, 3, 1] 2 ∧ satOk ![3, 2, 3, 1] 3 ∧
    satSum ![3, 2, 3, 1] 2 + satSum ![3, 2, 3, 1] 3 = 0 := by
  decide +kernel

theorem sat_3_2_3_1_2 : satOk ![3, 2, 3, 1] 4 ∧ satOk ![3, 2, 3, 1] 5 ∧
    satSum ![3, 2, 3, 1] 4 + satSum ![3, 2, 3, 1] 5 = 0 := by
  decide +kernel

theorem sat_3_2_3_1_3 : satOk ![3, 2, 3, 1] 6 ∧ satOk ![3, 2, 3, 1] 7 ∧
    satSum ![3, 2, 3, 1] 6 + satSum ![3, 2, 3, 1] 7 = 8 := by
  decide +kernel

theorem sat_3_2_3_2_0 : satOk ![3, 2, 3, 2] 0 ∧ satOk ![3, 2, 3, 2] 1 ∧
    satSum ![3, 2, 3, 2] 0 + satSum ![3, 2, 3, 2] 1 = 16 := by
  decide +kernel

theorem sat_3_2_3_2_1 : satOk ![3, 2, 3, 2] 2 ∧ satOk ![3, 2, 3, 2] 3 ∧
    satSum ![3, 2, 3, 2] 2 + satSum ![3, 2, 3, 2] 3 = 0 := by
  decide +kernel

theorem sat_3_2_3_2_2 : satOk ![3, 2, 3, 2] 4 ∧ satOk ![3, 2, 3, 2] 5 ∧
    satSum ![3, 2, 3, 2] 4 + satSum ![3, 2, 3, 2] 5 = 0 := by
  decide +kernel

theorem sat_3_2_3_2_3 : satOk ![3, 2, 3, 2] 6 ∧ satOk ![3, 2, 3, 2] 7 ∧
    satSum ![3, 2, 3, 2] 6 + satSum ![3, 2, 3, 2] 7 = 16 := by
  decide +kernel

theorem sat_3_2 : ∀ c d : Fin 4, proper ![3, 2, c, d] → satCert ![3, 2, c, d] := by
  intro c d
  fin_cases c <;> fin_cases d
  exacts [fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_3_2_0_1_0 sat_3_2_0_1_1 sat_3_2_0_1_2
      sat_3_2_0_1_3 (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_3_2_0_2_0 sat_3_2_0_2_1 sat_3_2_0_2_2
      sat_3_2_0_2_3 (by decide),
    fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_3_2_1_0_0 sat_3_2_1_0_1 sat_3_2_1_0_2
      sat_3_2_1_0_3 (by decide),
    fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_3_2_1_2_0 sat_3_2_1_2_1 sat_3_2_1_2_2
      sat_3_2_1_2_3 (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_3_2_3_0_0 sat_3_2_3_0_1 sat_3_2_3_0_2
      sat_3_2_3_0_3 (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_3_2_3_1_0 sat_3_2_3_1_1 sat_3_2_3_1_2
      sat_3_2_3_1_3 (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_3_2_3_2_0 sat_3_2_3_2_1 sat_3_2_3_2_2
      sat_3_2_3_2_3 (by decide),
    fun h => absurd h (by decide)]

end HardinA233164Split
