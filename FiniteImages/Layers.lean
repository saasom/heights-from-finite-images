module
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Isomorphisms

/-! Counting the layers of a common image without choosing a basis of the image. -/

open LinearMap
namespace FiniteImages
universe u
variable {R : Type*} {C P : Type u} [CommRing R] [AddCommGroup C] [Module R C]
  [AddCommGroup P] [Module R P]

public theorem card_diagonal {ι : Type*} [Fintype ι] {A B : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] (f : ∀ i, A i →ₗ[R] B i) :
    Nat.card (range (piMap f)) = ∏ i, Nat.card (range (f i)) := by
  rw [← Nat.card_pi]
  let g : (∀ i, range (f i)) → range (piMap f) := fun y =>
    ⟨fun i => (y i).val, by
      choose x hx using fun i => (y i).property
      exact ⟨x, funext hx⟩⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro x y h
    exact funext fun i => Subtype.ext (congrFun (congrArg Subtype.val h) i)
  · rintro ⟨_, x, rfl⟩
    exact ⟨fun i => ⟨_, x i, rfl⟩, rfl⟩

private theorem count (f : C →ₗ[R] P) (U : Submodule R C) :
    Nat.card (U ⊓ ker f : Submodule R C) * Nat.card (U.map f) = Nat.card U := by
  have h : Nat.card (ker (f.domRestrict U)) * Nat.card (range (f.domRestrict U)) = Nat.card U :=
    AddSubgroup.card_ker_mul_card_range (f.domRestrict U).toAddMonoidHom
  rw [ker_domRestrict, range_domRestrict, Nat.card_congr
    (Submodule.equivMapOfInjective U.subtype U.subtype_injective _).toEquiv,
    Submodule.map_comap_subtype] at h
  exact h

private theorem monotone_card [Finite C] {A B : Submodule R C} (h : A ≤ B) :
    Nat.card A ≤ Nat.card B :=
  Nat.card_le_card_of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

private theorem layer_mono (p : R) (f : C →ₗ[R] P) (h : ℕ) :
    range (p^(h+1) • f) ≤ range (p^h • f) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨p • x, by simp only [smul_apply, map_smul, pow_succ, mul_smul]⟩

/-- Multiplication by p on the image counts the socle, which embeds in the
socle of the target layer. In the source the kernel of f can only shrink
on passing to the next layer. Both estimates are written without division. -/
public theorem layer_bounds [Finite C] [Finite P] (p : R) (f : C →ₗ[R] P) (h : ℕ) (b : ℕ)
    (hb : Nat.card (range (p^h • (LinearMap.id : C →ₗ[R] C))) =
          b * Nat.card (range (p^(h+1) • (LinearMap.id : C →ₗ[R] C))) ∨
          Nat.card (range (p^h • (LinearMap.id : P →ₗ[R] P))) =
          b * Nat.card (range (p^(h+1) • (LinearMap.id : P →ₗ[R] P)))) :
    Nat.card (range (p^h • f)) ≤ b * Nat.card (range (p^(h+1) • f)) := by
  rcases hb with hb | hb
  · let A (j : ℕ) := range (p^j • (LinearMap.id : C →ₗ[R] C))
    have eqn (j) : Nat.card (A j ⊓ ker f : Submodule R C) * Nat.card (range (p^j • f)) =
        Nat.card (A j) := by
      have e : p^j • f = f.comp (p^j • LinearMap.id) := by ext; simp
      rw [e, range_comp]
      exact count f _
    apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := ↥(A h ⊓ ker f : Submodule R C)))
    rw [eqn, hb, ← eqn (h+1), mul_left_comm]
    exact Nat.mul_le_mul_right _ (monotone_card (inf_le_inf_right _ (layer_mono p _ h)))
  · let m := p • (LinearMap.id : P →ₗ[R] P)
    have eqn {V : Type u} [AddCommGroup V] [Module R V] (g : V →ₗ[R] P) :
        Nat.card (range (p^h • g) ⊓ ker m : Submodule R P) * Nat.card (range (p^(h+1) • g)) =
        Nat.card (range (p^h • g)) := by
      have e : p^(h+1) • g = m.comp (p^h • g) := by ext; simp only [m, smul_apply, comp_apply, id_apply, pow_succ', mul_smul]
      rw [e, range_comp]
      exact count m _
    rw [← eqn LinearMap.id] at hb
    have he := Nat.eq_of_mul_eq_mul_right Nat.card_pos hb
    rw [← eqn f, ← he]
    apply Nat.mul_le_mul_right
    apply monotone_card
    apply inf_le_inf_right
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩

end FiniteImages
