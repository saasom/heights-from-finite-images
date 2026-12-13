module
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
Degree-six, three-puncture exclusion. Replace t with -X, absorbing signs in
the coefficients. The columns are X^i (X+1)^j. Each surviving support admits
a linear combination of coefficient functionals detecting just one column.
-/

open Polynomial

namespace FiniteImages
/-- Exponents of X and X+1. -/
public abbrev Pair := ℕ × ℕ
/-- The pairs (i,j) with fixed i and i+j ≤ 6. -/
@[expose] public def row (i : ℕ) := (List.range (7 - i)).map fun j => (i,j)
/-- The positive-i part of the degree-six triangle, in lexicographic order. -/
@[expose] public def rest := (List.range 6).flatMap fun i => row (i+1)
/-- Number of columns of order zero at -1. -/
@[expose] public def countJ (s : List Pair) := s.countP fun p => p.2 == 0
/-- Number of columns of order zero at infinity in degree six. -/
@[expose] public def countK (s : List Pair) := s.countP fun p => p.1 + p.2 == 6

private def score (w : List (ℕ × ℤ)) (p : Pair) : ℤ :=
  (w.map (fun z => if p.1 ≤ z.1 then z.2 * (p.2.choose (z.1 - p.1) : ℤ) else 0)).sum
private def forms : List (List (ℕ × ℤ)) := [
  [(1, 1)],
  [(2, 1)],
  [(5, 1)],
  [(3, 1)],
  [(4, 1)],
  [(1, 5), (2, -2)],
  [(0, 4), (1, -1)],
  [(0, 5), (1, -1)],
  [(0, 3), (1, -1)],
  [(0, 2), (1, -1)],
  [(1, 2), (2, -1)],
  [(2, 4), (3, -3)],
  [(3, 3), (4, -4)],
  [(4, 2), (5, -5)],
  [(1, 1), (5, -1)],
  [(5, 1), (6, -6)],
  [(1, 3), (2, -2)],
  [(0, 1), (1, -1)],
  [(1, 1), (2, -1)],
  [(2, 1), (4, -1)],
  [(2, 1), (3, -1)],
  [(0, 6), (2, -1)],
  [(0, 10), (2, -1)],
  [(3, 1), (4, -2)],
  [(1, 1), (2, -2)],
  [(4, 1), (5, -5)],
  [(0, 3), (2, -1)],
  [(0, 15), (1, -5), (2, 1)],
  [(1, 10), (3, -3)],
  [(3, 3), (5, -10)],
  [(4, 1), (6, -15)],
  [(1, 10), (2, -8), (3, 3)],
  [(3, 1), (4, -1)],
  [(2, 2), (3, -3)],
  [(4, 1), (5, -2)],
  [(5, 1), (6, -5)],
  [(1, 2), (2, -2), (3, 1)],
  [(1, 2), (3, -1)],
  [(0, 1), (2, -1)],
  [(0, 10), (3, -1)],
  [(2, 2), (3, -1)],
  [(2, 1), (5, -1)],
  [(2, 2), (3, -3), (4, 2)],
  [(1, 1), (4, -1)],
  [(1, 10), (3, -9), (4, 8)],
  [(1, 5), (4, -2)],
  [(1, 1), (6, -6)],
  [(0, 10), (1, -4), (2, 1)],
  [(0, 24), (1, -9), (2, 2)],
  [(0, 5), (4, -1)],
  [(0, 1), (5, -1)],
  [(1, 15), (2, -14), (3, 6)],
  [(0, 10), (2, -2), (3, 1)],
  [(0, 40), (1, -10), (3, 1)],
  [(1, 15), (2, -2), (3, -3)],
  [(0, 60), (2, -16), (3, 9)],
  [(1, 1), (3, -1)],
  [(0, 15), (1, -7), (2, 2)],
  [(0, 9), (1, -4), (2, 1)],
  [(2, 1), (3, -3)],
  [(1, 5), (2, -3), (4, 1)],
  [(2, 2), (5, -5)],
  [(0, 10), (2, -3), (3, 2)],
  [(0, 4), (3, -1)],
  [(2, 3), (3, -2)],
  [(3, 2), (4, -3)],
  [(1, 1), (3, -3)],
  [(4, 1), (5, -4)],
  [(1, 20), (2, -18), (3, 7)],
  [(1, 1), (5, -5)],
  [(2, 1), (6, -15)],
  [(2, 3), (3, -6), (4, 5)],
  [(2, 1), (4, -2)],
  [(3, 1), (4, -4)],
  [(3, 1), (5, -10)],
  [(0, 6), (1, -3), (2, 1)],
  [(0, 20), (1, -6), (3, 1)],
  [(0, 28), (1, -8), (3, 1)],
  [(0, 5), (3, -1), (4, 1)],
  [(0, 45), (1, -10), (4, 1)],
  [(2, 2), (4, -1)],
  [(3, 3), (4, -2)],
  [(3, 1), (5, -2)],
  [(4, 2), (5, -3)],
  [(4, 1), (6, -10)],
  [(5, 1), (6, -4)],
  [(0, 9), (2, -1), (5, 1)],
  [(2, 8), (3, -11), (4, 6)],
  [(2, 12), (3, -15), (4, 8)],
  [(1, 10), (2, -16), (3, 9)],
  [(3, 1), (6, -20)],
  [(0, 1), (3, -1)],
  [(0, 1), (4, -1)],
  [(0, 15), (2, -2), (4, 1)],
  [(0, 24), (1, -5), (5, 1)]]

private def test (u v : List Pair) : Bool :=
  decide (countJ u + countJ v < 2) || decide (countK u + countK v < 2) ||
  forms.any fun w => ((u ++ v).countP fun p => score w p != 0) == 1

private def run (u : List Pair) := (rest.sublistsLen (5-u.length)).all (test u)

private theorem two : ((row 0).sublistsLen 2).all run = true := by decide +kernel
private theorem three : ((row 0).sublistsLen 3).all run = true := by decide +kernel
private theorem four : ((row 0).sublistsLen 4).all run = true := by decide +kernel

private theorem detected (u v : List Pair) (hu : u.Sublist (row 0)) (hv : v.Sublist rest)
    (hn : u.length + v.length = 5) (hi : 2 ≤ u.length) (hi' : u.length < 5)
    (hj : 2 ≤ countJ u + countJ v) (hk : 2 ≤ countK u + countK v) :
    ∃ w : List (ℕ × ℤ), ((u ++ v).countP fun p => score w p != 0) = 1 := by
  have t : run u = true := by
    have : u.length = 2 ∨ u.length = 3 ∨ u.length = 4 := by omega
    rcases this with h | h | h
    · exact List.all_eq_true.mp two u (List.mem_sublistsLen.mpr ⟨hu,h⟩)
    · exact List.all_eq_true.mp three u (List.mem_sublistsLen.mpr ⟨hu,h⟩)
    · exact List.all_eq_true.mp four u (List.mem_sublistsLen.mpr ⟨hu,h⟩)
  have t' : test u v = true :=
    List.all_eq_true.mp t v (List.mem_sublistsLen.mpr ⟨hv,by omega⟩)
  simp only [test, decide_eq_false (Nat.not_lt.mpr hj), decide_eq_false (Nat.not_lt.mpr hk),
    Bool.false_or, List.any_eq_true, beq_iff_eq] at t'
  obtain ⟨w, _, h⟩ := t'
  exact ⟨w,h⟩

variable {K : Type*} [Field K]

private def readCoeffs (w : List (ℕ × ℤ)) (f : K[X]) : K :=
  (w.map fun z => (z.2 : K) * f.coeff z.1).sum

private theorem read_column (w : List (ℕ × ℤ)) (p : Pair) (c : K) (f : K[X]) :
    readCoeffs w (C c * (X^p.1 * (X+1)^p.2) + f) =
      (score w p : K) * c + readCoeffs w f := by
  induction w with
  | nil => simp [readCoeffs, score]
  | cons z w ih =>
    simp only [readCoeffs, score, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_add_one_pow]
    split <;> simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_zero] <;> ring

private theorem read_sum (w : List (ℕ × ℤ)) (s : List Pair) (c : Pair → K) :
    readCoeffs w (s.map (fun p => C (c p) * (X^p.1 * (X+1)^p.2))).sum =
      (s.map fun p => (score w p : K) * c p).sum := by
  induction s with
  | nil => simp [readCoeffs]
  | cons p s ih => simp only [List.map_cons, List.sum_cons, read_column, ih]

/-- In lexicographic order write the five distinct exponent pairs as u ++ v,
where u has i=0 and v has i>0. At each of 0, -1 and infinity at least two
columns have order zero. At zero at least one has positive order. Then no
linear relation can have every coefficient nonzero. -/
public theorem no_degree_six_three_puncture_circuit [CharZero K]
    (u v : List Pair) (hu : u.Sublist (row 0)) (hv : v.Sublist rest)
    (hn : u.length + v.length = 5) (hi : 2 ≤ u.length) (hi' : u.length < 5)
    (hj : 2 ≤ countJ u + countJ v) (hk : 2 ≤ countK u + countK v)
    (c : Pair → K) (hc : ∀ p ∈ u ++ v, c p ≠ 0) :
    ((u ++ v).map fun p => C (c p) * (X^p.1 * (X+1)^p.2)).sum ≠ 0 := by
  obtain ⟨w,hw⟩ := detected u v hu hv hn hi hi' hj hk
  intro he
  have hz := read_sum w (u ++ v) c
  rw [he] at hz
  let keep := fun p => score w p != 0
  let term := fun p => (score w p : K) * c p
  have eq (l : List Pair) : (l.map term).sum = ((l.filter keep).map term).sum := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      by_cases h : score w p = 0 <;> simp [keep, term, h]
  have len : ((u ++ v).filter keep).length = 1 := by
    rw [← List.countP_eq_length_filter]; exact hw
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp len
  have mem : p ∈ (u ++ v).filter keep := by simp [hp]
  obtain ⟨hm,hk'⟩ := List.mem_filter.mp mem
  have nz : (score w p : K) ≠ 0 := by
    exact Int.cast_ne_zero.mpr (by simpa [keep] using hk')
  change readCoeffs w (0 : K[X]) = ((u ++ v).map term).sum at hz
  rw [eq,hp] at hz
  simp [readCoeffs, term, nz, hc p hm] at hz

end FiniteImages
