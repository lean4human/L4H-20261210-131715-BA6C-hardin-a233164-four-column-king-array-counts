import HardinA233164Split.Seeds1

/-! Hardin's A233164 count with the split certificates.

This restates `result` of the trureturing module `HardinA233164KingStrip`
(1161e97e) for the same count `a`. The proof is the trureturing proof from
`continuation` to `result`. Only the two kernel decisions differ:
`saturated_certificate` is collected from the 336 decisions of
`HardinA233164Split.Sat01` to `Sat32`, and `finite_certificate` from the 44
decisions of `Seeds0` and `Seeds1` and four decisions over the first rows. -/

open scoped BigOperators
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233196Strip
  (Seen beta colour_bond_iff good finish widthNormal widthLegal widthStep widthV
    widthTotal width_counting_bridge)

namespace HardinA233164Split

theorem saturated_certificate : ∀ p : Boundary, proper p →
    (∀ c : Row, rowLegal c ∧ compatible p c ∧ good saturated c →
      finish saturated c = saturated ∧ proper (pairs c) ∧ kind (pairs c) = kind p) ∧
    step (fun _ _ => 1) saturated p = rate (kind p) := by
  intro p
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : Fin 4, p = ![a, b, c, d] :=
    ⟨p 0, p 1, p 2, p 3, boundary_eta p⟩
  revert c d
  fin_cases a <;> fin_cases b
  exacts [fun _ _ h => (h.1 0 rfl).elim, sat_0_1,
    sat_0_2, sat_0_3,
    sat_1_0, fun _ _ h => (h.1 0 rfl).elim,
    sat_1_2, sat_1_3,
    sat_2_0, sat_2_1,
    fun _ _ h => (h.1 0 rfl).elim, sat_2_3,
    sat_3_0, sat_3_1,
    sat_3_2, fun _ _ h => (h.1 0 rfl).elim]

theorem seed_rows (c : Row) (hc : initial c) :
    seedCert c (seedTab true c) (seedTab false c) := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3 : Fin 8, c = ![x0, x1, x2, x3] :=
    ⟨c 0, c 1, c 2, c 3, row_eta c⟩
  rcases initial_rows x0 x1 x2 x3 hc with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact seed_0_1_0_1
  · rw [h]
    exact seed_0_1_0_2
  · rw [h]
    exact seed_0_1_0_6
  · rw [h]
    exact seed_0_1_2_0
  · rw [h]
    exact seed_0_1_2_1
  · rw [h]
    exact seed_0_1_2_3
  · rw [h]
    exact seed_0_1_2_6
  · rw [h]
    exact seed_0_1_2_7
  · rw [h]
    exact seed_0_1_7_1
  · rw [h]
    exact seed_0_1_7_2
  · rw [h]
    exact seed_0_1_7_6

theorem finite_certificate :
    (∀ c : Row, initial c → ∀ d : Row,
      rowLegal d ∧ compatible (pairs c) d ∧ good (finish (false,false,false) c) d →
      finish (finish (false,false,false) c) d = saturated ∧ proper (pairs d)) ∧
    total (fun _ _ => 1) = 11 ∧
    (∀ b : Bool, total (step (fun _ p => if kind p = b then 1 else 0)) =
      if b then 16 else 48) := by
  refine ⟨fun c hc => (seed_rows c hc).1, ?_, ?_⟩
  · change ∑ c : Row, seedCnt (fun _ => 1) c = 11
    rw [sum_row]
    exact initial_count
  · intro b
    have h : total (step (fun _ p => if kind p = b then 1 else 0)) =
        ∑ c : Row, seedCnt (seedTab b) c := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c 0 = 0 ∧ rowLegal c ∧ good (false, false, false) c
      · change (if c 0 = 0 ∧ rowLegal c ∧ good (false, false, false) c then
            step (fun _ p => if kind p = b then 1 else 0) (finish (false, false, false) c)
              (pairs c) else 0) =
          (if c 0 = 0 ∧ rowLegal c ∧ good (false, false, false) c then seedTab b c else 0)
        rw [ite_eq_left hc, ite_eq_left hc]
        cases b
        exacts [(seed_rows c hc).2.2, (seed_rows c hc).2.1]
      · change (if c 0 = 0 ∧ rowLegal c ∧ good (false, false, false) c then
            step (fun _ p => if kind p = b then 1 else 0) (finish (false, false, false) c)
              (pairs c) else 0) =
          (if c 0 = 0 ∧ rowLegal c ∧ good (false, false, false) c then seedTab b c else 0)
        rw [ite_eq_right hc, ite_eq_right hc]
    rw [h, sum_row]
    cases b
    exacts [seed_total_false, seed_total_true]

theorem continuation (n : ℕ) (p : Boundary) (hp : proper p) :
    v n saturated p = rate (kind p)^n := by
  induction n generalizing p with
  | zero => simp [v, widthV]
  | succ n ih =>
    change step (v n) saturated p = _
    have he : ∀ c : Row,
        (if rowLegal c ∧ compatible p c ∧ good saturated c then
          v n (finish saturated c) (pairs c) else 0) =
        (if rowLegal c ∧ compatible p c ∧ good saturated c then (1 : ℤ) else 0) *
          rate (kind p)^n := by
      intro c
      by_cases hc : rowLegal c ∧ compatible p c ∧ good saturated c
      · have hh := (saturated_certificate p hp).1 c hc
        rw [ite_eq_left hc, ite_eq_left hc, hh.1, ih (pairs c) hh.2.1, hh.2.2, one_mul]
      · simp [hc]
    change (∑ c : Row, if rowLegal c ∧ compatible p c ∧ good saturated c then
      v n (finish saturated c) (pairs c) else 0) = _
    simp_rw [he]
    rw [← Finset.sum_mul]
    change step (fun _ _ => 1) saturated p * rate (kind p)^n = _
    rw [(saturated_certificate p hp).2, pow_succ']

theorem seed_congr (f g : Seen → Boundary → ℤ)
    (he : ∀ p, proper p → f saturated p = g saturated p) :
    total (step f) = total (step g) := by
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : initial c
  · change (if initial c then step f (finish (false,false,false) c) (pairs c) else 0) =
      (if initial c then step g (finish (false,false,false) c) (pairs c) else 0)
    rw [ite_eq_left hc, ite_eq_left hc]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : rowLegal d ∧ compatible (pairs c) d ∧ good (finish (false,false,false) c) d
    · have hh := finite_certificate.1 c hc d hd
      simp only [ite_eq_left hd, hh.1]
      exact he (pairs d) hh.2
    · simp only [ite_eq_right hd]
  · change (if initial c then _ else 0) = (if initial c then _ else 0)
    simp only [ite_eq_right hc]

theorem seed_linear (f g : Seen → Boundary → ℤ) (x y : ℤ) :
    total (step (fun s p => x*f s p + y*g s p)) = x*total (step f) + y*total (step g) := by
  have hi (P : Prop) [Decidable P] (a b : ℤ) :
      (if P then x*a+y*b else 0) = x*(if P then a else 0)+y*(if P then b else 0) := by
    split_ifs <;> ring
  have hs : step (fun s p => x*f s p+y*g s p) =
      fun s p => x*step f s p+y*step g s p := by
    funext s p
    unfold step widthStep
    simp only [hi, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hs]
  unfold total widthTotal
  simp only [hi, Finset.sum_add_distrib, Finset.mul_sum]

theorem count_formula (n : ℕ) : (a (n+2) : ℤ) = 16*32^n+48*16^n := by
  rw [show n+2=(n+1)+1 by omega, counting_bridge]
  change total (step (v n)) = _
  rw [seed_congr (v n)
    (fun _ p => 32^n*(if kind p = true then 1 else 0)+16^n*(if kind p = false then 1 else 0))
    (by
      intro p hp
      rw [continuation n p hp]
      cases hk : kind p <;> simp [rate])]
  rw [seed_linear]
  rw [finite_certificate.2.2 true, finite_certificate.2.2 false]
  norm_num
  ring

theorem initial_counts : a 1 = 11 ∧ a 2 = 64 ∧ a 3 = 1280 := by
  have h1 := counting_bridge 0
  change (a 1 : ℤ) = total (fun _ _ => 1) at h1
  rw [finite_certificate.2.1] at h1
  have h2 : (a 2 : ℤ) = 64 := (count_formula 0).trans (by norm_num)
  have h3 : (a 3 : ℤ) = 1280 := (count_formula 1).trans (by norm_num)
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

theorem recurrence (n : ℕ) :
    (a (n+4) : ℤ) = 48*a (n+3)-512*a (n+2) := by
  rw [show n+4=(n+2)+2 by omega, count_formula,
    show n+3=(n+1)+2 by omega, count_formula, count_formula]
  simp only [pow_succ]
  ring

theorem closed_formula (n : ℕ) :
    a (n+2) = 4^(2*(n+2)-3)*(2^(n+2)+12) := by
  have h : a (n+2) = 16*32^n+48*16^n := by exact_mod_cast count_formula n
  rw [h, show 2*(n+2)-3 = 2*n+1 by omega, pow_succ, pow_mul, pow_add]
  norm_num
  have hp : (32:ℕ)^n = 16^n*2^n := by rw [← mul_pow]; norm_num
  rw [hp]
  ring

theorem zero_count : a 0 = 0 := by simp [a, Legal]

open PowerSeries in
theorem product_identity :
    (1-16*X)*(1-32*X)*(PowerSeries.mk fun n => (a n : ℚ)) =
      X*(11-464*X+3840*X^2) := by
  let F : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)
  have hp : (1-16*X)*(1-32*X)*F = F-48*(F*X^1)+512*(F*X^2) := by ring
  have hr : (X*(11-464*X+3840*X^2) : PowerSeries ℚ) = 11*X-464*X^2+3840*X^3 := by ring
  change (1-16*X)*(1-32*X)*F = _
  rw [hp,hr]
  ext n
  simp only [map_add,map_sub,coeff_ofNat_mul,coeff_mul_X_pow',coeff_X,coeff_X_pow,F,coeff_mk]
  by_cases hn : 4 ≤ n
  · simp only [ite_eq_left (show 1 ≤ n by omega), ite_eq_left (show 2 ≤ n by omega),
      ite_eq_right (show n ≠ 1 by omega), ite_eq_right (show n ≠ 2 by omega),
      ite_eq_right (show n ≠ 3 by omega)]
    have hh : (a (n-4+4) : ℚ) = 48*a (n-4+3)-512*a (n-4+2) := by
      exact_mod_cast recurrence (n-4)
    rw [show n-4+4=n by omega, show n-4+3=n-1 by omega,
      show n-4+2=n-2 by omega] at hh
    linarith
  · interval_cases n <;> norm_num [zero_count,initial_counts.1,
      initial_counts.2.1,initial_counts.2.2]

open PowerSeries in
/-- The complete literal-count event, including every positive-height formula. -/
theorem result :
    a 1 = 11 ∧ a 2 = 64 ∧ a 3 = 1280 ∧
    (∀ n : ℕ, 1 < n → a n = 4^(2*n-3)*(2^n+12)) ∧
    (∀ n : ℕ, 3 < n → (a n : ℤ) = 48*a (n-1)-512*a (n-2)) ∧
    (PowerSeries.mk fun n => (a n : ℚ)) =
      X*(11-464*X+3840*X^2)*((1-16*X)*(1-32*X))⁻¹ := by
  refine ⟨initial_counts.1, initial_counts.2.1, initial_counts.2.2, ?_, ?_, ?_⟩
  · intro n hn
    simpa only [show n-2+2=n by omega] using closed_formula (n-2)
  · intro n hn
    simpa only [show n-4+4=n by omega, show n-4+3=n-1 by omega,
      show n-4+2=n-2 by omega] using recurrence (n-4)
  · apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp :
      constantCoeff ((1-16*X)*(1-32*X) : PowerSeries ℚ) ≠ 0)).2
    rw [mul_comm]
    exact product_identity

end HardinA233164Split
