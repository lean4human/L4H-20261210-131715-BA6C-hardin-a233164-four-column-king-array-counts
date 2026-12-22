import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233196Strip
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases

/-! Definitions for the split certificate of Hardin's A233164 count.

The definitions from `Row` to `initial`, `normal_iff`, `bonds_iff` and
`counting_bridge` repeat the trureturing module `HardinA233164KingStrip`
(1161e97e) without `private`, so that the helper modules can share them.
The slice predicates and sums below cut the two kernel decisions of that
module by the first colour of a row. `sat_of_pairs` and `seed_of_pairs`
collect four slice decisions into one boundary or one initial row. -/

open scoped BigOperators
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233196Strip
  (Seen beta colour_bond_iff good finish widthNormal widthLegal widthStep widthV
    widthTotal width_counting_bridge)

namespace HardinA233164Split

abbrev Row := Fin 4 → Fin 8
abbrev Boundary := Fin 4 → Fin 4

def rowLegal (c : Row) : Prop :=
  ∀ j : Fin 3, c j.castSucc ≠ c j.succ ∧ (c j.castSucc).val + (c j.succ).val ≠ 7

def bonds (c d : Row) : Prop :=
  (∀ j, c j ≠ d j ∧ (c j).val + (d j).val ≠ 7) ∧
    (∀ j : Fin 3,
      (c j.castSucc ≠ d j.succ ∧ (c j.castSucc).val + (d j.succ).val ≠ 7) ∧
      (c j.succ ≠ d j.castSucc ∧ (c j.succ).val + (d j.castSucc).val ≠ 7))

def pairs (c : Row) : Boundary := fun j => beta (c j)
def compatible (p : Boundary) (c : Row) : Prop :=
  (∀ j, p j ≠ beta (c j)) ∧
    (∀ j : Fin 3, p j.castSucc ≠ beta (c j.succ) ∧ p j.succ ≠ beta (c j.castSucc))

instance (c : Row) : Decidable (rowLegal c) := inferInstanceAs (Decidable (∀ _, _ ∧ _))
instance (c d : Row) : Decidable (bonds c d) :=
  inferInstanceAs (Decidable ((∀ _, _ ∧ _) ∧ (∀ _, (_ ∧ _) ∧ (_ ∧ _))))
instance (p : Boundary) (c : Row) : Decidable (compatible p c) :=
  inferInstanceAs (Decidable ((∀ _, _) ∧ (∀ _, _ ∧ _)))

theorem bonds_iff (c d : Row) : bonds c d ↔ compatible (pairs c) d := by
  simp only [bonds, colour_bond_iff, compatible, pairs]

def Normal {n : ℕ} (A : Fin n × Fin 4 → Fin 8) : Prop :=
  ∀ p,
    ((A p = 2 ∨ A p = 3 ∨ A p = 4 ∨ A p = 5 ∨ A p = 6) →
      ∃ q, 4*q.1.val + q.2.val < 4*p.1.val + p.2.val ∧ A q = 1) ∧
    ((A p = 3 ∨ A p = 4 ∨ A p = 5) →
      ∃ q, 4*q.1.val + q.2.val < 4*p.1.val + p.2.val ∧ A q = 2) ∧
    (A p = 4 → ∃ q, 4*q.1.val + q.2.val < 4*p.1.val + p.2.val ∧ A q = 3)

def Legal {n : ℕ} (A : Fin n × Fin 4 → Fin 8) : Prop :=
  (∃ i : Fin n, i.val = 0 ∧ A (i, 0) = 0) ∧
  (∀ i, rowLegal (fun j => A (i,j))) ∧
  (∀ (i : Fin n) (h : i.val+1<n), bonds (fun j => A (i,j))
    (fun j => A (⟨i.val+1,h⟩,j))) ∧ Normal A

instance {n : ℕ} (A : Fin n × Fin 4 → Fin 8) : Decidable (Normal A) :=
  inferInstanceAs (Decidable (∀ _, (_ → _) ∧ (_ → _) ∧ (_ → _)))
instance {n : ℕ} (A : Fin n × Fin 4 → Fin 8) : Decidable (Legal A) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Literal array count, zero at height zero. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin n × Fin 4 → Fin 8 => Legal A)).card

theorem normal_iff {n : ℕ} (A : Fin n × Fin 4 → Fin 8) :
    widthNormal (false,false,false) (fun i j => A (i,j)) ↔ Normal A := by
  have he (i : Fin n) (j : Fin 4) (d : Fin 8) :
      (∃ r k, (r < i ∨ r = i ∧ k < j) ∧ A (r,k) = d) ↔
      ∃ q, 4*q.1.val+q.2.val < 4*i.val+j.val ∧ A q = d := by
    constructor
    · rintro ⟨r,k,h,hc⟩
      refine ⟨(r,k), ?_, hc⟩
      change 4*r.val+k.val < 4*i.val+j.val
      rcases h with h | ⟨h,hk⟩ <;> simp_all only [Fin.lt_def] <;> omega
    · rintro ⟨⟨r,k⟩,h,hc⟩
      dsimp only [Prod.fst, Prod.snd] at h
      refine ⟨r,k,?_,hc⟩
      by_cases hr : r < i
      · exact Or.inl hr
      · right
        have eq : r = i := Fin.ext (by simp only [Fin.lt_def] at hr; omega)
        exact ⟨eq, by simp only [Fin.lt_def]; omega⟩
  change (∀ i j, (((A (i,j)=2 ∨ A (i,j)=3 ∨ A (i,j)=4 ∨ A (i,j)=5 ∨ A (i,j)=6) →
    (false : Bool)=true ∨ ∃ r k, (r < i ∨ r = i ∧ k < j) ∧ A (r,k)=1) ∧
    ((A (i,j)=3 ∨ A (i,j)=4 ∨ A (i,j)=5) →
      (false : Bool)=true ∨ ∃ r k, (r < i ∨ r = i ∧ k < j) ∧ A (r,k)=2) ∧
    (A (i,j)=4 → (false : Bool)=true ∨ ∃ r k, (r < i ∨ r = i ∧ k < j) ∧ A (r,k)=3))) ↔ _
  simp only [Bool.false_eq_true, false_or, he, Normal, Prod.forall]

abbrev v := widthV rowLegal pairs compatible
abbrev total := widthTotal rowLegal pairs
abbrev step := widthStep rowLegal pairs compatible

theorem counting_bridge (n : ℕ) : (a (n+1) : ℤ) = total (v n) := by
  have hc : Finset.univ.filter (fun A : Fin (n+1) × Fin 4 → Fin 8 => Legal A) =
      Finset.univ.filter (fun A : Fin (n+1) × Fin 4 → Fin 8 => widthLegal rowLegal bonds A) := by
    ext A
    simp [widthLegal, Legal, normal_iff]
  rw [a, hc]
  exact width_counting_bridge rowLegal pairs compatible bonds bonds_iff n

def saturated : Seen := (true,true,true)
def proper (p : Boundary) : Prop :=
  (∀ j : Fin 3, p j.castSucc ≠ p j.succ) ∧ p 0 ≠ p 3
instance (p : Boundary) : Decidable (proper p) :=
  inferInstanceAs (Decidable (_ ∧ _))
def kind (p : Boundary) : Bool := decide (p 0 = p 2 ∧ p 1 = p 3)
def rate (b : Bool) : ℤ := if b then 32 else 16
def initial (c : Row) : Prop := c 0 = 0 ∧ rowLegal c ∧ good (false,false,false) c
instance (c : Row) : Decidable (initial c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! Rows as four colours. -/

theorem row_eta (c : Row) : c = ![c 0, c 1, c 2, c 3] := by
  funext i
  fin_cases i <;> rfl

theorem boundary_eta (p : Boundary) : p = ![p 0, p 1, p 2, p 3] := by
  funext i
  fin_cases i <;> rfl

theorem sum_row (g : Row → ℤ) :
    ∑ c : Row, g c = ∑ x0 : Fin 8, ∑ x1 : Fin 8, ∑ x2 : Fin 8, ∑ x3 : Fin 8,
      g ![x0, x1, x2, x3] := by
  let e : Fin 8 × Fin 8 × Fin 8 × Fin 8 ≃ Row :=
    { toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2]
      invFun := fun c => (c 0, c 1, c 2, c 3)
      left_inv := fun _ => rfl
      right_inv := fun c => (row_eta c).symm }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

/-! Slices of the saturated certificate: rows after a proper boundary `p`
whose first colour is `x`. -/

def okSat (p : Boundary) (c : Row) : Prop :=
  rowLegal c ∧ compatible p c ∧ good saturated c →
    finish saturated c = saturated ∧ proper (pairs c) ∧ kind (pairs c) = kind p
instance (p : Boundary) (c : Row) : Decidable (okSat p c) :=
  inferInstanceAs (Decidable (_ → _))

def satOk (p : Boundary) (x : Fin 8) : Prop :=
  ∀ x1 x2 x3 : Fin 8, okSat p ![x, x1, x2, x3]
instance (p : Boundary) (x : Fin 8) : Decidable (satOk p x) :=
  Nat.decidableForallFin _

def cntSat (p : Boundary) (c : Row) : ℤ :=
  if rowLegal c ∧ compatible p c ∧ good saturated c then 1 else 0

def satSum (p : Boundary) (x : Fin 8) : ℤ :=
  ∑ x1 : Fin 8, ∑ x2 : Fin 8, ∑ x3 : Fin 8, cntSat p ![x, x1, x2, x3]

/-- The statement of `saturated_certificate` for one boundary. -/
def satCert (p : Boundary) : Prop :=
  (∀ c : Row, rowLegal c ∧ compatible p c ∧ good saturated c →
      finish saturated c = saturated ∧ proper (pairs c) ∧ kind (pairs c) = kind p) ∧
    step (fun _ _ => 1) saturated p = rate (kind p)

theorem sat_of_pairs (p : Boundary) (n0 n1 n2 n3 : ℤ)
    (h0 : satOk p 0 ∧ satOk p 1 ∧ satSum p 0 + satSum p 1 = n0)
    (h1 : satOk p 2 ∧ satOk p 3 ∧ satSum p 2 + satSum p 3 = n1)
    (h2 : satOk p 4 ∧ satOk p 5 ∧ satSum p 4 + satSum p 5 = n2)
    (h3 : satOk p 6 ∧ satOk p 7 ∧ satSum p 6 + satSum p 7 = n3)
    (hr : rate (kind p) = n0 + n1 + n2 + n3) : satCert p := by
  refine ⟨?_, ?_⟩
  · intro c
    obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3 : Fin 8, c = ![x0, x1, x2, x3] :=
      ⟨c 0, c 1, c 2, c 3, row_eta c⟩
    fin_cases x0
    exacts [h0.1 x1 x2 x3, h0.2.1 x1 x2 x3, h1.1 x1 x2 x3, h1.2.1 x1 x2 x3,
      h2.1 x1 x2 x3, h2.2.1 x1 x2 x3, h3.1 x1 x2 x3, h3.2.1 x1 x2 x3]
  · have hs : step (fun _ _ => 1) saturated p = ∑ c : Row, cntSat p c := rfl
    rw [hs, sum_row, Fin.sum_univ_eight, hr]
    change satSum p 0 + satSum p 1 + satSum p 2 + satSum p 3 + satSum p 4 + satSum p 5 +
      satSum p 6 + satSum p 7 = _
    linarith [h0.2.2, h1.2.2, h2.2.2, h3.2.2]

/-! Slices of the finite certificate: rows `d` after an initial row `r` whose
first colour is `x`. -/

def okSeed (r d : Row) : Prop :=
  rowLegal d ∧ compatible (pairs r) d ∧ good (finish (false,false,false) r) d →
    finish (finish (false,false,false) r) d = saturated ∧ proper (pairs d)
instance (r d : Row) : Decidable (okSeed r d) :=
  inferInstanceAs (Decidable (_ → _))

def seedOk (r : Row) (x : Fin 8) : Prop :=
  ∀ x1 x2 x3 : Fin 8, okSeed r ![x, x1, x2, x3]
instance (r : Row) (x : Fin 8) : Decidable (seedOk r x) :=
  Nat.decidableForallFin _

def cntSeed (b : Bool) (r d : Row) : ℤ :=
  if rowLegal d ∧ compatible (pairs r) d ∧ good (finish (false,false,false) r) d then
    (if kind (pairs d) = b then 1 else 0) else 0

def seedSum (b : Bool) (r : Row) (x : Fin 8) : ℤ :=
  ∑ x1 : Fin 8, ∑ x2 : Fin 8, ∑ x3 : Fin 8, cntSeed b r ![x, x1, x2, x3]

/-- What the finite certificate needs about one initial row. -/
def seedCert (r : Row) (t f : ℤ) : Prop :=
  (∀ d : Row, rowLegal d ∧ compatible (pairs r) d ∧ good (finish (false,false,false) r) d →
      finish (finish (false,false,false) r) d = saturated ∧ proper (pairs d)) ∧
    step (fun _ p => if kind p = true then 1 else 0) (finish (false,false,false) r) (pairs r) = t ∧
    step (fun _ p => if kind p = false then 1 else 0) (finish (false,false,false) r) (pairs r) = f

theorem seed_of_pairs (r : Row) (t0 t1 t2 t3 f0 f1 f2 f3 t f : ℤ)
    (h0 : seedOk r 0 ∧ seedOk r 1 ∧ seedSum true r 0 + seedSum true r 1 = t0 ∧
      seedSum false r 0 + seedSum false r 1 = f0)
    (h1 : seedOk r 2 ∧ seedOk r 3 ∧ seedSum true r 2 + seedSum true r 3 = t1 ∧
      seedSum false r 2 + seedSum false r 3 = f1)
    (h2 : seedOk r 4 ∧ seedOk r 5 ∧ seedSum true r 4 + seedSum true r 5 = t2 ∧
      seedSum false r 4 + seedSum false r 5 = f2)
    (h3 : seedOk r 6 ∧ seedOk r 7 ∧ seedSum true r 6 + seedSum true r 7 = t3 ∧
      seedSum false r 6 + seedSum false r 7 = f3)
    (ht : t = t0 + t1 + t2 + t3) (hf : f = f0 + f1 + f2 + f3) : seedCert r t f := by
  refine ⟨?_, ?_, ?_⟩
  · intro d
    obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ x0 x1 x2 x3 : Fin 8, d = ![x0, x1, x2, x3] :=
      ⟨d 0, d 1, d 2, d 3, row_eta d⟩
    fin_cases x0
    exacts [h0.1 x1 x2 x3, h0.2.1 x1 x2 x3, h1.1 x1 x2 x3, h1.2.1 x1 x2 x3,
      h2.1 x1 x2 x3, h2.2.1 x1 x2 x3, h3.1 x1 x2 x3, h3.2.1 x1 x2 x3]
  · have hs : step (fun _ p => if kind p = true then 1 else 0) (finish (false,false,false) r)
        (pairs r) = ∑ d : Row, cntSeed true r d := rfl
    rw [hs, sum_row, Fin.sum_univ_eight, ht]
    change seedSum true r 0 + seedSum true r 1 + seedSum true r 2 + seedSum true r 3 +
      seedSum true r 4 + seedSum true r 5 + seedSum true r 6 + seedSum true r 7 = _
    linarith [h0.2.2.1, h1.2.2.1, h2.2.2.1, h3.2.2.1]
  · have hs : step (fun _ p => if kind p = false then 1 else 0) (finish (false,false,false) r)
        (pairs r) = ∑ d : Row, cntSeed false r d := rfl
    rw [hs, sum_row, Fin.sum_univ_eight, hf]
    change seedSum false r 0 + seedSum false r 1 + seedSum false r 2 + seedSum false r 3 +
      seedSum false r 4 + seedSum false r 5 + seedSum false r 6 + seedSum false r 7 = _
    linarith [h0.2.2.2, h1.2.2.2, h2.2.2.2, h3.2.2.2]

end HardinA233164Split
