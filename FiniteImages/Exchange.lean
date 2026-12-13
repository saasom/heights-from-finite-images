module
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Coordinates dual to a fixed row basis, with blocks constant along basis exchanges. -/

namespace FiniteImages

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
      (∀ i, L i x' = t (block i) * L i x) → logImage L x' = logImage L x) := by
  classical
  have same (i j) (h : L i (Pi.single j 1) ≠ 0) : block i = block (b j) := by
    apply exchange j i
    let f := LinearMap.pi (fun k => if k = j then L i else LinearMap.proj k)
    have e : (fun x : Fin s → ℚ => fun k => if k = j then L i x else x k) = ⇑f := by
      funext x k
      by_cases h : k = j <;> simp [f,h]
    rw [e]
    suffices hin : Function.Injective f from ⟨hin,LinearMap.surjective_of_injective hin⟩
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [← e] at hx
    have z : x = x j • Pi.single j (1 : ℚ) := by
      funext k
      by_cases hk : k = j
      · simp [hk]
      · simpa [hk] using congrFun hx k
    have hz : L i x = 0 := by simpa using congrFun hx j
    rw [z, map_smul, smul_eq_mul] at hz
    rw [z, (mul_eq_zero.mp hz).resolve_right h, zero_smul]
  have expansion (y : Fin s → ℚ) (i) : L i y = ∑ j, y j * L i (Pi.single j 1) := by
    conv => lhs; rw [← Finset.univ_sum_single y, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext k
    by_cases hk : k = j <;> simp [hk]
  let part (y : Fin s → ℚ) (c : κ) (j : Fin s) := if block (b j) = c then y j else 0
  have split (y : Fin s → ℚ) : (∑ c, part y c) = y ∧
      ∀ c i, block i ≠ c → L i (part y c) = 0 := by
    constructor
    · funext j
      simp [Finset.sum_apply,part]
    · intro c i h
      rw [expansion]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hz : L i (Pi.single j 1) = 0
      · rw [hz,mul_zero]
      · simp [part, ← same i j hz, h]
  constructor
  · intro y
    refine ⟨part y,split y,?_⟩
    rintro u ⟨sum,supp⟩
    funext c j
    unfold part
    split
    · next h =>
      rw [← sum, Finset.sum_apply, Finset.sum_eq_single c]
      · intro d _ hd
        rw [← basis j (u d)]
        exact supp _ _ (h ▸ hd.symm)
      · simp
    · next h => rw [← basis j (u c)]; exact supp _ _ h
  · intro x x' t ht hx
    have scale (a : κ → ℚ) (y : Fin s → ℚ) (i) :
        L i (∑ c, a c • part y c) = a (block i) * L i y := by
      simp only [map_sum, map_smul, smul_eq_mul]
      conv => rhs; rhs; rw [← (split y).1, map_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : block i = c
      · rw [h]
      · rw [(split y).2 c i h, mul_zero,mul_zero]
    apply Set.Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      refine ⟨∑ c, (t c)⁻¹ • part y c, funext fun i => ?_⟩
      dsimp only
      rw [scale (fun c => (t c)⁻¹), hx, div_mul_eq_div_div, inv_mul_eq_div]
    · rintro _ ⟨y,rfl⟩
      refine ⟨∑ c, t c • part y c, funext fun i => ?_⟩
      dsimp only
      rw [scale, hx, mul_div_mul_left _ _ (ht _)]

/-- A grid larger in each coordinate than the number of excluded normals
contains a point avoiding them all, given any witness off their kernels. -/
public theorem grid_avoidance {κ : Type*} [Fintype κ]
    (F : Finset ((κ → ℚ) →ₗ[ℚ] ℚ)) (G : Finset ℚ) (size : F.card < G.card)
    (x : κ → ℚ) (miss : ∀ f ∈ F, f x ≠ 0) :
    ∃ t : κ → ℚ, (∀ c, t c ∈ G) ∧ ∀ f ∈ F, f t ≠ 0 := by
  classical
  suffices ∀ S : Finset κ, ∃ t : κ → ℚ, (∀ c ∈ S, t c ∈ G) ∧ ∀ f ∈ F, f t ≠ 0 by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨x, by simp, miss⟩
  | @insert c S hc ih =>
    obtain ⟨t,mem,h⟩ := ih
    let v (z : ℚ) := t + (z - t c) • Pi.single c (1 : ℚ)
    have ev (f : (κ → ℚ) →ₗ[ℚ] ℚ) (z) : f (v z) = f t + (z-t c) * f (Pi.single c 1) := by
      unfold v; rw [map_add, map_smul, smul_eq_mul]
    let bad (f : (κ → ℚ) →ₗ[ℚ] ℚ) := t c - f t / f (Pi.single c 1)
    obtain ⟨z,hz,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((Finset.card_image_le (f := bad) (s := F)).trans_lt size)
    refine ⟨v z, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [v]
      · have ne : j ≠ c := fun e => hc (e ▸ hj)
        simpa [v,ne] using mem j hj
    intro f hf he
    rw [ev] at he
    apply out
    apply Finset.mem_image.mpr
    refine ⟨f,hf,?_⟩
    have nz : f (Pi.single c 1) ≠ 0 := by
      intro h0
      rw [h0,mul_zero,add_zero] at he
      exact h f hf he
    unfold bad
    rw [sub_eq_iff_eq_add', eq_comm, ← eq_sub_iff_add_eq, div_eq_iff nz]
    linear_combination he

end FiniteImages
