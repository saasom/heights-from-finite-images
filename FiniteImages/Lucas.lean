module
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two successive Lucas recurrences in one induction step. -/

namespace FiniteImages
variable {m : ℕ}
private def extend (a b : Fin (m+1) → ℕ) : Fin (m+2) → ℕ :=
  fun i => Fin.snoc (α := fun _ => ℕ) a 0 i + Fin.cons (α := fun _ => ℕ) 0 b i

private theorem extend_zero (a b : Fin (m+1) → ℕ) : extend a b 0 = a 0 := by
  simp [extend]

private theorem extend_pos (a b : Fin (m+1) → ℕ) (ha : a 0 = 1) (hb : ∀ i, 0 < b i) :
    ∀ i, 0 < extend a b i := by
  refine Fin.cases (by rw [extend_zero, ha]; exact Nat.zero_lt_one) fun i => ?_
  simp only [extend, Fin.cons_succ]
  exact Nat.add_pos_right _ (hb i)

private def value (a : Fin (m+1) → ℕ) (u : ℕ) := ∑ i, a i * u ^ (i : ℕ)

private theorem step (a b : Fin (m+1) → ℕ) (u : ℕ) :
    value (extend a b) u = value a u + u * value b u := by
  unfold value extend
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    simp
  · rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, Fin.val_succ, pow_succ]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem pair (m : ℕ) :
    ∃ a b : Fin (m+1) → ℕ, a 0 = 1 ∧ (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      ∀ x : ℕ, (x+1)^(2*m+1) = x^(2*m+1) + value a ((x+1)*x) ∧
        (x+1)^(2*m) + x^(2*m) = value b ((x+1)*x) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, fun _ => 2, rfl, by simp, by simp, ?_⟩
    simp [value]
  | succ m ih =>
    obtain ⟨a,b,ha,pa,pb,h⟩ := ih
    refine ⟨extend a (b+a), extend a b, (extend_zero _ _).trans ha,
      extend_pos _ _ ha (fun i => Nat.add_pos_left (pb i) _), extend_pos _ _ ha pb, ?_⟩
    intro x
    obtain ⟨odd,even⟩ := h x
    let u := (x+1)*x
    have ev : (x+1)^(2*(m+1)) + x^(2*(m+1)) = value (extend a b) u := by
      rw [step, ← even, show 2*(m+1) = 2*m+2 by ring]
      unfold u
      calc
        _ = (x+1)^(2*m+1) + (x+1)*x*((x+1)^(2*m) + x^(2*m)) - x^(2*m+1) := by
          apply Nat.eq_sub_of_add_eq
          ring
        _ = _ := by rw [odd]; omega
    refine ⟨?_, ev⟩
    have plus : value (b+a) u = value b u + value a u := by
      simp [value, add_mul, Finset.sum_add_distrib]
    have ee : value (extend a (b+a)) u = value (extend a b) u + u * value a u := by
      rw [step, step, plus]; ring
    rw [ee, ← ev, show 2*(m+1) = 2*m+2 by ring]
    unfold u
    apply Nat.add_left_cancel (n := (x+1)*x*x^(2*m+1))
    calc
      _ = x^(2*m+2+1) + ((x+1)^(2*m+2) + x^(2*m+2)) + (x+1)*x*(x+1)^(2*m+1) := by ring
      _ = _ := by rw [odd]; ring

public theorem lucas_coefficients (m : ℕ) :
    ∃ a : Fin (m+1) → ℕ, a 0 = 1 ∧ (∀ i, 0 < a i) ∧ ∀ x : ℕ,
      (x+1)^(2*m+1) = x^(2*m+1) + ∑ i, a i * ((x+1)*x) ^ (i : ℕ) := by
  obtain ⟨a,_,ha,pa,_,h⟩ := pair m
  exact ⟨a,ha,pa,fun x => (h x).1⟩

end FiniteImages
