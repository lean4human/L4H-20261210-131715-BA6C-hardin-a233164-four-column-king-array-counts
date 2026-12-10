import Mathlib

/- Literal four-column arrays with free boundaries. -/
private abbrev Row := Fin 4 → Fin 8

private def rowLegal (c : Row) : Prop :=
  ∀ j : Fin 3, c j.castSucc ≠ c j.succ ∧ (c j.castSucc).val + (c j.succ).val ≠ 7

private def bonds (c d : Row) : Prop :=
  (∀ j, c j ≠ d j ∧ (c j).val + (d j).val ≠ 7) ∧
    (∀ j : Fin 3,
      (c j.castSucc ≠ d j.succ ∧ (c j.castSucc).val + (d j.succ).val ≠ 7) ∧
      (c j.succ ≠ d j.castSucc ∧ (c j.succ).val + (d j.castSucc).val ≠ 7))

private instance (c : Row) : Decidable (rowLegal c) := inferInstanceAs (Decidable (∀ _, _ ∧ _))
private instance (c d : Row) : Decidable (bonds c d) :=
  inferInstanceAs (Decidable ((∀ _, _ ∧ _) ∧ (∀ _, (_ ∧ _) ∧ (_ ∧ _))))

private def hardinA233164Normal {n : ℕ} (A : Fin n × Fin 4 → Fin 8) : Prop :=
  ∀ p,
    ((A p = 2 ∨ A p = 3 ∨ A p = 4 ∨ A p = 5 ∨ A p = 6) →
      ∃ q, 4*q.1.val + q.2.val < 4*p.1.val + p.2.val ∧ A q = 1) ∧
    ((A p = 3 ∨ A p = 4 ∨ A p = 5) →
      ∃ q, 4*q.1.val + q.2.val < 4*p.1.val + p.2.val ∧ A q = 2) ∧
    (A p = 4 → ∃ q, 4*q.1.val + q.2.val < 4*p.1.val + p.2.val ∧ A q = 3)

private def Legal {n : ℕ} (A : Fin n × Fin 4 → Fin 8) : Prop :=
  (∃ i : Fin n, i.val = 0 ∧ A (i, 0) = 0) ∧
  (∀ i, rowLegal (fun j => A (i,j))) ∧
  (∀ (i : Fin n) (h : i.val+1<n), bonds (fun j => A (i,j))
    (fun j => A (⟨i.val+1,h⟩,j))) ∧ hardinA233164Normal A

private instance {n : ℕ} (A : Fin n × Fin 4 → Fin 8) : Decidable (hardinA233164Normal A) :=
  inferInstanceAs (Decidable (∀ _, (_ → _) ∧ (_ → _) ∧ (_ → _)))
private instance {n : ℕ} (A : Fin n × Fin 4 → Fin 8) : Decidable (Legal A) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Literal array count, zero at height zero. -/
private def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin n × Fin 4 → Fin 8 => Legal A)).card

open PowerSeries in
def wishpool_target_prop : Prop :=
    a 1 = 11 ∧ a 2 = 64 ∧ a 3 = 1280 ∧
    (∀ n : ℕ, 1 < n → a n = 4^(2*n-3)*(2^n+12)) ∧
    (∀ n : ℕ, 3 < n → (a n : ℤ) = 48*a (n-1)-512*a (n-2)) ∧
    (PowerSeries.mk fun n => (a n : ℚ)) =
      X*(11-464*X+3840*X^2)*((1-16*X)*(1-32*X))⁻¹
