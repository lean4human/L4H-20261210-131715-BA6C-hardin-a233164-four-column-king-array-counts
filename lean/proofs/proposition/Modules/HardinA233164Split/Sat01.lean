import HardinA233164Split.Basic

/-! Saturated boundaries that start with the pair classes 0 and 1.

The trureturing module `HardinA233164KingStrip` (1161e97e) checks every proper
boundary with one kernel decision over all 4096 rows. Here each decision covers
the 1024 rows whose first colour lies in one pair `{2k, 2k+1}`. -/

namespace HardinA233164Split

theorem sat_0_1_0_1_0 : satOk ![0, 1, 0, 1] 0 ∧ satOk ![0, 1, 0, 1] 1 ∧
    satSum ![0, 1, 0, 1] 0 + satSum ![0, 1, 0, 1] 1 = 0 := by
  decide +kernel

theorem sat_0_1_0_1_1 : satOk ![0, 1, 0, 1] 2 ∧ satOk ![0, 1, 0, 1] 3 ∧
    satSum ![0, 1, 0, 1] 2 + satSum ![0, 1, 0, 1] 3 = 16 := by
  decide +kernel

theorem sat_0_1_0_1_2 : satOk ![0, 1, 0, 1] 4 ∧ satOk ![0, 1, 0, 1] 5 ∧
    satSum ![0, 1, 0, 1] 4 + satSum ![0, 1, 0, 1] 5 = 16 := by
  decide +kernel

theorem sat_0_1_0_1_3 : satOk ![0, 1, 0, 1] 6 ∧ satOk ![0, 1, 0, 1] 7 ∧
    satSum ![0, 1, 0, 1] 6 + satSum ![0, 1, 0, 1] 7 = 0 := by
  decide +kernel

theorem sat_0_1_0_2_0 : satOk ![0, 1, 0, 2] 0 ∧ satOk ![0, 1, 0, 2] 1 ∧
    satSum ![0, 1, 0, 2] 0 + satSum ![0, 1, 0, 2] 1 = 0 := by
  decide +kernel

theorem sat_0_1_0_2_1 : satOk ![0, 1, 0, 2] 2 ∧ satOk ![0, 1, 0, 2] 3 ∧
    satSum ![0, 1, 0, 2] 2 + satSum ![0, 1, 0, 2] 3 = 8 := by
  decide +kernel

theorem sat_0_1_0_2_2 : satOk ![0, 1, 0, 2] 4 ∧ satOk ![0, 1, 0, 2] 5 ∧
    satSum ![0, 1, 0, 2] 4 + satSum ![0, 1, 0, 2] 5 = 8 := by
  decide +kernel

theorem sat_0_1_0_2_3 : satOk ![0, 1, 0, 2] 6 ∧ satOk ![0, 1, 0, 2] 7 ∧
    satSum ![0, 1, 0, 2] 6 + satSum ![0, 1, 0, 2] 7 = 0 := by
  decide +kernel

theorem sat_0_1_0_3_0 : satOk ![0, 1, 0, 3] 0 ∧ satOk ![0, 1, 0, 3] 1 ∧
    satSum ![0, 1, 0, 3] 0 + satSum ![0, 1, 0, 3] 1 = 0 := by
  decide +kernel

theorem sat_0_1_0_3_1 : satOk ![0, 1, 0, 3] 2 ∧ satOk ![0, 1, 0, 3] 3 ∧
    satSum ![0, 1, 0, 3] 2 + satSum ![0, 1, 0, 3] 3 = 8 := by
  decide +kernel

theorem sat_0_1_0_3_2 : satOk ![0, 1, 0, 3] 4 ∧ satOk ![0, 1, 0, 3] 5 ∧
    satSum ![0, 1, 0, 3] 4 + satSum ![0, 1, 0, 3] 5 = 8 := by
  decide +kernel

theorem sat_0_1_0_3_3 : satOk ![0, 1, 0, 3] 6 ∧ satOk ![0, 1, 0, 3] 7 ∧
    satSum ![0, 1, 0, 3] 6 + satSum ![0, 1, 0, 3] 7 = 0 := by
  decide +kernel

theorem sat_0_1_2_1_0 : satOk ![0, 1, 2, 1] 0 ∧ satOk ![0, 1, 2, 1] 1 ∧
    satSum ![0, 1, 2, 1] 0 + satSum ![0, 1, 2, 1] 1 = 0 := by
  decide +kernel

theorem sat_0_1_2_1_1 : satOk ![0, 1, 2, 1] 2 ∧ satOk ![0, 1, 2, 1] 3 ∧
    satSum ![0, 1, 2, 1] 2 + satSum ![0, 1, 2, 1] 3 = 8 := by
  decide +kernel

theorem sat_0_1_2_1_2 : satOk ![0, 1, 2, 1] 4 ∧ satOk ![0, 1, 2, 1] 5 ∧
    satSum ![0, 1, 2, 1] 4 + satSum ![0, 1, 2, 1] 5 = 8 := by
  decide +kernel

theorem sat_0_1_2_1_3 : satOk ![0, 1, 2, 1] 6 ∧ satOk ![0, 1, 2, 1] 7 ∧
    satSum ![0, 1, 2, 1] 6 + satSum ![0, 1, 2, 1] 7 = 0 := by
  decide +kernel

theorem sat_0_1_2_3_0 : satOk ![0, 1, 2, 3] 0 ∧ satOk ![0, 1, 2, 3] 1 ∧
    satSum ![0, 1, 2, 3] 0 + satSum ![0, 1, 2, 3] 1 = 0 := by
  decide +kernel

theorem sat_0_1_2_3_1 : satOk ![0, 1, 2, 3] 2 ∧ satOk ![0, 1, 2, 3] 3 ∧
    satSum ![0, 1, 2, 3] 2 + satSum ![0, 1, 2, 3] 3 = 8 := by
  decide +kernel

theorem sat_0_1_2_3_2 : satOk ![0, 1, 2, 3] 4 ∧ satOk ![0, 1, 2, 3] 5 ∧
    satSum ![0, 1, 2, 3] 4 + satSum ![0, 1, 2, 3] 5 = 8 := by
  decide +kernel

theorem sat_0_1_2_3_3 : satOk ![0, 1, 2, 3] 6 ∧ satOk ![0, 1, 2, 3] 7 ∧
    satSum ![0, 1, 2, 3] 6 + satSum ![0, 1, 2, 3] 7 = 0 := by
  decide +kernel

theorem sat_0_1_3_1_0 : satOk ![0, 1, 3, 1] 0 ∧ satOk ![0, 1, 3, 1] 1 ∧
    satSum ![0, 1, 3, 1] 0 + satSum ![0, 1, 3, 1] 1 = 0 := by
  decide +kernel

theorem sat_0_1_3_1_1 : satOk ![0, 1, 3, 1] 2 ∧ satOk ![0, 1, 3, 1] 3 ∧
    satSum ![0, 1, 3, 1] 2 + satSum ![0, 1, 3, 1] 3 = 8 := by
  decide +kernel

theorem sat_0_1_3_1_2 : satOk ![0, 1, 3, 1] 4 ∧ satOk ![0, 1, 3, 1] 5 ∧
    satSum ![0, 1, 3, 1] 4 + satSum ![0, 1, 3, 1] 5 = 8 := by
  decide +kernel

theorem sat_0_1_3_1_3 : satOk ![0, 1, 3, 1] 6 ∧ satOk ![0, 1, 3, 1] 7 ∧
    satSum ![0, 1, 3, 1] 6 + satSum ![0, 1, 3, 1] 7 = 0 := by
  decide +kernel

theorem sat_0_1_3_2_0 : satOk ![0, 1, 3, 2] 0 ∧ satOk ![0, 1, 3, 2] 1 ∧
    satSum ![0, 1, 3, 2] 0 + satSum ![0, 1, 3, 2] 1 = 0 := by
  decide +kernel

theorem sat_0_1_3_2_1 : satOk ![0, 1, 3, 2] 2 ∧ satOk ![0, 1, 3, 2] 3 ∧
    satSum ![0, 1, 3, 2] 2 + satSum ![0, 1, 3, 2] 3 = 8 := by
  decide +kernel

theorem sat_0_1_3_2_2 : satOk ![0, 1, 3, 2] 4 ∧ satOk ![0, 1, 3, 2] 5 ∧
    satSum ![0, 1, 3, 2] 4 + satSum ![0, 1, 3, 2] 5 = 8 := by
  decide +kernel

theorem sat_0_1_3_2_3 : satOk ![0, 1, 3, 2] 6 ∧ satOk ![0, 1, 3, 2] 7 ∧
    satSum ![0, 1, 3, 2] 6 + satSum ![0, 1, 3, 2] 7 = 0 := by
  decide +kernel

theorem sat_0_1 : ∀ c d : Fin 4, proper ![0, 1, c, d] → satCert ![0, 1, c, d] := by
  intro c d
  fin_cases c <;> fin_cases d
  exacts [fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_0_1_0_1_0 sat_0_1_0_1_1 sat_0_1_0_1_2
      sat_0_1_0_1_3 (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_0_1_0_2_0 sat_0_1_0_2_1 sat_0_1_0_2_2
      sat_0_1_0_2_3 (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_0_1_0_3_0 sat_0_1_0_3_1 sat_0_1_0_3_2
      sat_0_1_0_3_3 (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_0_1_2_1_0 sat_0_1_2_1_1 sat_0_1_2_1_2
      sat_0_1_2_1_3 (by decide),
    fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_0_1_2_3_0 sat_0_1_2_3_1 sat_0_1_2_3_2
      sat_0_1_2_3_3 (by decide),
    fun h => absurd h (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_0_1_3_1_0 sat_0_1_3_1_1 sat_0_1_3_1_2
      sat_0_1_3_1_3 (by decide),
    fun _ => sat_of_pairs _ _ _ _ _ sat_0_1_3_2_0 sat_0_1_3_2_1 sat_0_1_3_2_2
      sat_0_1_3_2_3 (by decide),
    fun h => absurd h (by decide)]

end HardinA233164Split
