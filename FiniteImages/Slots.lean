module
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-! Order matrices of five sections on a curve. -/

namespace FiniteImages

/-- First and second slots may be assigned arbitrarily among tied rows.
The remaining entries are at most χ. Two zeros per column exclude q ≤ 2
when the rows are distinct and the common degree is positive. -/
public theorem five_section_three_puncture_bound {q d χ : ℕ} (hq : q ≤ 3)
    (E : Fin 5 → Fin q → ℕ) (rows : ∀ i, ∑ j, E i j = d)
    (units : ∀ j, ∃ i k, i ≠ k ∧ E i j = 0 ∧ E k j = 0)
    (slots : ∀ j, ∃ a b : Fin 5, a ≠ b ∧ E b j ≤ 3*χ ∧
      ∀ i, i ≠ a → i ≠ b → E i j ≤ χ) :
    d ≤ 5*χ ∧ (Function.Injective E → 0 < d → 3 ≤ q) := by
  constructor
  · choose a b spec using slots
    let S := Finset.univ.image a
    have small : S.card ≤ 3 := Finset.card_image_le.trans (by simpa)
    have large : 1 < Sᶜ.card := by rw [Finset.card_compl]; simp; omega
    obtain ⟨i,hi,k,hk,ne⟩ := Finset.one_lt_card.mp large
    by_contra! bad
    let T (l : Fin 5) := Finset.univ.filter fun j => l = b j
    have two (l) (hl : l ∈ Sᶜ) : 2 ≤ (T l).card := by
      have avoid (j) : l ≠ a j := fun e => (Finset.mem_compl.mp hl)
        (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e.symm⟩)
      by_contra! h
      have bound (j) : E l j ≤ χ + if l = b j then 2*χ else 0 := by
        obtain ⟨_,sec,rest⟩ := spec j
        split
        · next e => rw [e]; omega
        · next e => simpa using rest l (avoid j) e
      apply bad.not_ge
      calc
        d = ∑ j, E l j := (rows l).symm
        _ ≤ ∑ j, (χ + if l = b j then 2*χ else 0) := Finset.sum_le_sum fun j _ => bound j
        _ = q*χ + (T l).card * (2*χ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [T]
        _ ≤ 3*χ + 1*(2*χ) := Nat.add_le_add (Nat.mul_le_mul_right _ hq)
          (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by omega
    have dis : Disjoint (T i) (T k) := by
      apply Finset.disjoint_left.mpr
      intro j h g
      exact ne ((Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp g).2.symm)
    have le := Finset.card_le_univ (T i ∪ T k)
    rw [Finset.card_union_of_disjoint dis, Fintype.card_fin] at le
    have := two i hi
    have := two k hk
    omega
  · intro inj pos
    by_contra! h
    interval_cases q
    · simpa [pos.ne] using rows 0
    · obtain ⟨i,k,ne,hi,hk⟩ := units 0
      have := rows i
      simp [hi,pos.ne] at this
    · obtain ⟨i,k,ne,hi,hk⟩ := units 0
      apply ne
      apply inj
      have ei := rows i
      have ek := rows k
      rw [Fin.sum_univ_two, hi, zero_add] at ei
      rw [Fin.sum_univ_two, hk, zero_add] at ek
      funext j
      exact Fin.cases (hi.trans hk.symm) (fun l => by
        have := Subsingleton.elim l 0
        subst l
        exact ei.trans ek.symm) j

end FiniteImages
