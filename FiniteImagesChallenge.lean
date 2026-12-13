module
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Rat.Cast.Order

/-! # Heights from finite images — comparison statements -/

namespace FiniteImages

/-- Cyclic factors with descending lengths, padded with zeros as needed. -/
public abbrev Blocks {R : Type*} [CommRing R] (p : R) {r : ℕ} (c : Fin r → ℕ) :=
  (i : Fin r) → R ⧸ Ideal.span {p ^ c i}

/-- The sharp image size for finite modules over a discrete valuation ring,
given cyclic presentations with weakly decreasing exponents. -/
public theorem dvr_maximum_image {S C P : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (π : S) (hπ : Irreducible π) [Finite (S ⧸ Ideal.span {π})]
    [AddCommGroup C] [Module S C] [AddCommGroup P] [Module S P]
    {r : ℕ} {c t : Fin r → ℕ} (hc : Antitone c) (ht : Antitone t)
    (e : C ≃ₗ[S] Blocks π c) (g : P ≃ₗ[S] Blocks π t) :
    IsGreatest (Set.range fun f : C →ₗ[S] P => Nat.card (LinearMap.range f))
      (Nat.card (S ⧸ Ideal.span {π}) ^ ∑ i, min (c i) (t i)) := by sorry

section
variable {ι : Type*} [Fintype ι] {r : ℕ} (p : ι → ℕ)

/-- A product of integer cyclic groups with moduli specified by their prime powers. -/
public abbrev IntegerBlocks (c : ι → Fin r → ℕ) :=
  (j : Fin r) → ℤ ⧸ Ideal.span {∏ i, (p i : ℤ) ^ c i j}

/-- The integer maximum, with each prime's exponents in descending order. -/
public theorem integer_maximum_image (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    {c t : ι → Fin r → ℕ} (hc : ∀ i, Antitone (c i)) (ht : ∀ i, Antitone (t i)) :
    IsGreatest (Set.range fun f : IntegerBlocks p c →ₗ[ℤ] IntegerBlocks p t =>
      Nat.card (LinearMap.range f)) (∏ i, p i ^ ∑ j, min (c i j) (t i j)) := by sorry

end

/-- If U lies strictly inside the sum-zero space and coordinatewise
multiplication by every annihilator preserves U, a single nonempty proper
subset sums to zero simultaneously on every member of U. -/
public theorem multiplication_duality {K ι : Type*} [Field K] [Fintype ι]
    (U : Submodule K (ι → K))
    (sumZero : ∀ x ∈ U, ∑ i, x i = 0)
    (proper : ∃ z : ι → K, (∑ i, z i) = 0 ∧ z ∉ U)
    (stable : ∀ u : ι → K, (∀ x ∈ U, ∑ i, u i * x i = 0) →
      ∀ y ∈ U, (fun i => u i * y i) ∈ U) :
    ∃ s : Finset ι, s.Nonempty ∧ s ≠ Finset.univ ∧ ∀ y ∈ U, ∑ i ∈ s, y i = 0 := by sorry

open UniqueFactorizationMonoid
variable {n : ℕ}

/-- Primitive nonzero entries with total sum zero and no proper zero subsum. -/
@[expose] public def Admissible (a : Fin n → ℤ) : Prop :=
  (∀ i, a i ≠ 0) ∧ Finset.univ.gcd (fun i => (a i).natAbs) = 1 ∧ (∑ i, a i) = 0 ∧
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, a i ≠ 0

/-- Logarithmic sup height of an integer tuple. -/
@[expose] public noncomputable def H (a : Fin n → ℤ) : ℝ :=
  Real.log (Finset.univ.sup (fun i => (a i).natAbs) : ℕ)

/-- Logarithm of the product of distinct primes dividing the coordinates. -/
@[expose] public noncomputable def P (a : Fin n → ℤ) : ℝ :=
  Real.log (radical (∏ i, (a i).natAbs) : ℕ)

/-- No additive constant works at slope 2n − 5, even for fixed n. -/
public theorem browkin_brzezinski_critical_slope_unbounded (n : ℕ) (hn : 3 ≤ n) (M : ℝ) :
    ∃ a : Fin n → ℤ, Admissible a ∧ H a - (2 * (n : ℝ) - 5) * P a > M := by sorry

/-- Arbitrarily high primitive tuples above every smaller slope. -/
public theorem browkin_brzezinski_general_lower (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (hη : 0 < η)
    (M : ℝ) : ∃ a : Fin n → ℤ, Admissible a ∧ H a > M ∧ H a > (2 * (n : ℝ) - 5 - η) * P a := by sorry

/-- First and second slots may be assigned arbitrarily among tied rows.
The remaining entries are at most χ. Two zeros per column exclude q ≤ 2
when the rows are distinct and the common degree is positive. -/
public theorem five_section_three_puncture_bound {q d χ : ℕ} (hq : q ≤ 3)
    (E : Fin 5 → Fin q → ℕ) (rows : ∀ i, ∑ j, E i j = d)
    (units : ∀ j, ∃ i k, i ≠ k ∧ E i j = 0 ∧ E k j = 0)
    (slots : ∀ j, ∃ a b : Fin 5, a ≠ b ∧ E b j ≤ 3*χ ∧
      ∀ i, i ≠ a → i ≠ b → E i j ≤ χ) :
    d ≤ 5*χ ∧ (Function.Injective E → 0 < d → 3 ≤ q) := by sorry

open Polynomial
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

/-- In lexicographic order write the five distinct exponent pairs as u ++ v,
where u has i=0 and v has i>0. At each of 0, -1 and infinity at least two
columns have order zero. At zero at least one has positive order. Then no
linear relation can have every coefficient nonzero. -/
public theorem no_degree_six_three_puncture_circuit {K : Type*} [Field K] [CharZero K]
    (u v : List Pair) (hu : u.Sublist (row 0)) (hv : v.Sublist rest)
    (hn : u.length + v.length = 5) (hi : 2 ≤ u.length) (hi' : u.length < 5)
    (hj : 2 ≤ countJ u + countJ v) (hk : 2 ≤ countK u + countK v)
    (c : Pair → K) (hc : ∀ p ∈ u ++ v, c p ≠ 0) :
    ((u ++ v).map fun p => C (c p) * (X^p.1 * (X+1)^p.2)).sum ≠ 0 := by sorry

/-- The image of the linear forms normalized by evaluation at x. -/
@[expose] public def logImage {s : ℕ} {ι : Type*} (L : ι → (Fin s → ℚ) →ₗ[ℚ] ℚ)
    (x : Fin s → ℚ) := Set.range fun y => fun i => L i y / L i x

/-- In coordinates given by a row basis, any partition respecting
single-row exchanges gives a direct sum and preserves the logarithmic
image under independent nonzero changes of scale. -/
public theorem exchange_splitting {s : ℕ} {ι κ : Type*} [Fintype κ]
    (L : ι → (Fin s → ℚ) →ₗ[ℚ] ℚ) (b : Fin s → ι) (basis : ∀ j x, L (b j) x = x j)
    (block : ι → κ) (exchange : ∀ j i, Function.Bijective
      (fun x : Fin s → ℚ => fun k => if k = j then L i x else x k) → block i = block (b j)) :
    (∀ y : Fin s → ℚ, ∃! u : κ → Fin s → ℚ,
      (∑ c, u c) = y ∧ ∀ c i, block i ≠ c → L i (u c) = 0) ∧
    (∀ (x x' : Fin s → ℚ) (t : κ → ℚ), (∀ c, t c ≠ 0) →
      (∀ i, L i x' = t (block i) * L i x) → logImage L x' = logImage L x) := by sorry

/-- A grid larger in each coordinate than the number of excluded normals
contains a point avoiding them all, given any witness off their kernels. -/
public theorem grid_avoidance {κ : Type*} [Fintype κ]
    (F : Finset ((κ → ℚ) →ₗ[ℚ] ℚ)) (G : Finset ℚ) (size : F.card < G.card)
    (x : κ → ℚ) (miss : ∀ f ∈ F, f x ≠ 0) :
    ∃ t : κ → ℚ, (∀ c, t c ∈ G) ∧ ∀ f ∈ F, f t ≠ 0 := by sorry

end FiniteImages
