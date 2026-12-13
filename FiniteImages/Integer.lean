module
public import FiniteImages.Local
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Integer invariant factors and the Chinese remainder theorem. -/

namespace FiniteImages
open LinearMap
variable {ι : Type*} [Fintype ι] {r : ℕ} (p : ι → ℕ)

/-- A product of integer cyclic groups with moduli specified by their prime powers. -/
public abbrev IntegerBlocks (c : ι → Fin r → ℕ) :=
  (j : Fin r) → ℤ ⧸ Ideal.span {∏ i, (p i : ℤ) ^ c i j}

private abbrev parts (c : ι → Fin r → ℕ) := (i : ι) → Blocks (p i : ℤ) (c i)

variable (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
omit [Fintype ι] in
include hp hd in
private theorem coprime {i j : ι} (h : i ≠ j) (a b : ℕ) :
    IsCoprime ((p i : ℤ)^a) ((p j : ℤ)^b) :=
  ((Nat.coprime_primes (hp i) (hp j)).mpr (hd.ne h)).isCoprime.pow

include hp hd in
private noncomputable def splitFactors (c : ι → Fin r → ℕ) :
    IntegerBlocks p c ≃ₗ[ℤ] parts p c := by
  let J (j : Fin r) (i : ι) := Ideal.span {(p i : ℤ) ^ c i j}
  have co (j) : Pairwise (Function.onFun IsCoprime (J j)) := fun _ _ h =>
    (Ideal.isCoprime_span_singleton_iff _ _).mpr (coprime p hp hd h _ _)
  have he (j) : Ideal.span {∏ i, (p i : ℤ) ^ c i j} = ⨅ i, J j i := by
    rw [← Ideal.prod_span_singleton]
    simpa [J] using Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := J j) (fun _ _ _ _ h => co j h)
  let e (j) : (ℤ ⧸ Ideal.span {∏ i, (p i : ℤ) ^ c i j}) ≃ₗ[ℤ] ((i : ι) → ℤ ⧸ J j i) := by
    rw [he]
    exact (Ideal.quotientInfRingEquivPiQuotient _ (co j)).toAddEquiv.toIntLinearEquiv
  exact (LinearEquiv.piCongrRight e).trans
    { toFun := fun x i j => x j i
      invFun := fun x j i => x i j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem kill (a : ℤ) (c : Fin r → ℕ) (x : Blocks a c) :
    a ^ (Finset.univ.sup c) • x = 0 := by
  funext i
  change a ^ (Finset.univ.sup c) • x i = 0
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (x i)
  rw [← hz, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, smul_eq_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Finset.le_sup (f := c) (Finset.mem_univ i))) _

include hp hd in
private theorem diagonal {c t : ι → Fin r → ℕ} (f : parts p c →ₗ[ℤ] parts p t) :
    ∃ g : ∀ i, Blocks (p i : ℤ) (c i) →ₗ[ℤ] Blocks (p i : ℤ) (t i), f = piMap g := by
  classical
  let d (i j : ι) := ((proj i).comp f).comp (LinearMap.single ℤ _ j)
  refine ⟨fun i => d i i, LinearMap.ext fun x => funext fun i => ?_⟩
  change ((proj i).comp f) x = d i i (x i)
  conv => lhs; rw [← Finset.univ_sum_single x]
  rw [map_sum, Finset.sum_eq_single i]
  · rfl
  · intro j _ h
    change d i j (x j) = 0
    obtain ⟨u,v,e⟩ := coprime p hp hd h (Finset.univ.sup (c j)) (Finset.univ.sup (t i))
    calc
      _ = (1 : ℤ) • d i j (x j) := (one_smul _ _).symm
      _ = 0 := by rw [← e, add_smul, mul_smul, mul_smul, ← map_smul, kill, kill,
        map_zero, smul_zero, smul_zero, add_zero]
  · simp

/-- The integer maximum, with each prime's exponents in descending order. -/
public theorem integer_maximum_image (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    {c t : ι → Fin r → ℕ} (hc : ∀ i, Antitone (c i)) (ht : ∀ i, Antitone (t i)) :
    IsGreatest (Set.range fun f : IntegerBlocks p c →ₗ[ℤ] IntegerBlocks p t =>
      Nat.card (LinearMap.range f)) (∏ i, p i ^ ∑ j, min (c i j) (t i j)) := by
  apply transport (splitFactors p hp hd c) (splitFactors p hp hd t)
  have h (i) : IsGreatest (Set.range fun f : Blocks (p i : ℤ) (c i) →ₗ[ℤ] Blocks (p i : ℤ) (t i) =>
      Nat.card (range f)) (p i ^ ∑ j, min (c i j) (t i j)) := by
    have ne := (hp i).ne_zero
    have h := local_maximum (p := (p i : ℤ)) (by exact_mod_cast ne)
      (Nat.finite_of_card_ne_zero (by rw [Int.card_ideal_quot]; exact ne)) (hc i) (ht i)
    rwa [Int.card_ideal_quot] at h
  constructor
  · choose g hg using fun i => (h i).1
    exact ⟨piMap g, (card_diagonal g).trans (Finset.prod_congr rfl fun i _ => hg i)⟩
  · rintro _ ⟨f,rfl⟩
    obtain ⟨g,rfl⟩ := diagonal p hp hd f
    dsimp only
    rw [card_diagonal]
    exact Finset.prod_le_prod fun i _ => (h i).2 ⟨g i,rfl⟩

end FiniteImages
