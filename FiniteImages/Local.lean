module
public import FiniteImages.Layers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Isomorphisms

/-! Cyclic factors, attenuation by a power, and the maximum common image. -/

namespace FiniteImages
open LinearMap

/-- Cyclic factors with descending lengths, padded with zeros as needed. -/
public abbrev Blocks {R : Type*} [CommRing R] (p : R) {r : ℕ} (c : Fin r → ℕ) :=
  (i : Fin r) → R ⧸ Ideal.span {p ^ c i}

section Counting
variable {R : Type*} [CommRing R] {p : R} {r : ℕ}
private abbrev I (p : R) (n : ℕ) := Ideal.span {p^n}

private noncomputable def shift (p : R) (t h : ℕ) : R →ₗ[R] R ⧸ I p t :=
  (I p t).mkQ.comp (p^h • LinearMap.id)

private theorem shift_ker [IsDomain R] (hp : p ≠ 0) (t h : ℕ) : ker (shift p t h) = I p (t-h) := by
  ext x
  simp only [mem_ker, shift, comp_apply, LinearMap.smul_apply, id_apply, smul_eq_mul,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, I, Ideal.mem_span_singleton]
  by_cases he : h ≤ t
  · conv => lhs; lhs; rw [← Nat.add_sub_of_le he, pow_add]
    exact mul_dvd_mul_iff_left (pow_ne_zero _ hp)
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
    exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) (one_dvd _)

variable [IsDedekindDomain R] [Infinite R]

private theorem cyclic (p : R) (t : ℕ) :
    Nat.card (R ⧸ I p t) = Nat.card (R ⧸ Ideal.span {p}) ^ t := by
  change (I p t).cardQuot = (Ideal.span {p}).cardQuot ^ t
  rw [← Ideal.absNorm_apply, ← Ideal.absNorm_apply, I, ← Ideal.span_singleton_pow, map_pow]

private theorem shift_card (hp : p ≠ 0) (t h : ℕ) :
    Nat.card (range (shift p t h)) = Nat.card (R ⧸ Ideal.span {p}) ^ (t-h) := by
  rw [← Nat.card_congr (shift p t h).quotKerEquivRange.toEquiv, shift_ker hp, cyclic]

private theorem common (hp : p ≠ 0) (c t : ℕ) : ∃ f : R ⧸ I p c →ₗ[R] R ⧸ I p t,
    Nat.card (range f) = Nat.card (R ⧸ Ideal.span {p}) ^ min c t := by
  have hk : I p c ≤ ker (shift p t (t-c)) := by
    rw [shift_ker hp, I, I, Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow _ (by omega)
  let f := (I p c).liftQ _ hk
  refine ⟨f, ?_⟩
  have he : range f = range (shift p t (t-c)) := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨(I p c).mkQ x,rfl⟩
  rw [he, shift_card hp, show t - (t-c) = min c t by omega]

private theorem depth (hp : p ≠ 0) (t h : ℕ) :
    Nat.card (range (p^h • (LinearMap.id : R ⧸ I p t →ₗ[R] R ⧸ I p t))) =
      Nat.card (R ⧸ Ideal.span {p}) ^ (t-h) := by
  rw [← shift_card hp]
  apply congrArg (fun U : Submodule R (R ⧸ I p t) => Nat.card U)
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x, map_smul (I p t).mkQ _ _⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(I p t).mkQ x, (map_smul (I p t).mkQ _ _).symm⟩

private theorem depth_card (hp : p ≠ 0) (c : Fin r → ℕ) (h : ℕ) :
    Nat.card (range (p^h • (LinearMap.id : Blocks p c →ₗ[R] Blocks p c))) =
      Nat.card (R ⧸ Ideal.span {p}) ^ ∑ i, (c i - h) := by
  let f (i) := p^h • (LinearMap.id : R ⧸ I p (c i) →ₗ[R] R ⧸ I p (c i))
  change Nat.card (range (piMap f)) = _
  rw [card_diagonal, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => depth hp _ _

private theorem difference (a : Fin r → ℕ) (h : ℕ) :
    (∑ i, (a i - h)) = (∑ i, if h < a i then 1 else 0) + ∑ i, (a i - (h+1)) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> omega

private theorem nested {c t : Fin r → ℕ} (hc : Antitone c) (ht : Antitone t) (h : ℕ) :
    (∀ i, h < c i → h < t i) ∨ (∀ i, h < t i → h < c i) := by
  by_contra! h'
  obtain ⟨⟨i,hi,hi'⟩, j,hj,hj'⟩ := h'
  rcases le_total i j with e | e
  · exact (not_lt.mpr hi') (hj.trans_le (ht e))
  · exact (not_lt.mpr hj') (hi.trans_le (hc e))

public theorem local_maximum (hp : p ≠ 0) (hf : Finite (R ⧸ Ideal.span {p}))
    {c t : Fin r → ℕ} (hc : Antitone c) (ht : Antitone t) :
    IsGreatest (Set.range fun f : Blocks p c →ₗ[R] Blocks p t => Nat.card (range f))
      (Nat.card (R ⧸ Ideal.span {p}) ^ ∑ i, min (c i) (t i)) := by
  let q := Nat.card (R ⧸ Ideal.span {p})
  have hq : 0 < q := Nat.card_pos
  have fin (a : Fin r → ℕ) : Finite (Blocks p a) := by
    have (i : Fin r) : Finite (R ⧸ I p (a i)) :=
      Nat.finite_of_card_ne_zero (by rw [cyclic]; exact (pow_pos hq _).ne')
    exact Pi.finite
  constructor
  · choose f eq using fun i => common hp (c i) (t i)
    refine ⟨piMap f, ?_⟩
    dsimp only
    rw [card_diagonal, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => eq i
  rintro _ ⟨f,rfl⟩
  let a := fun i => min (c i) (t i)
  let N := Finset.univ.sup c
  have endpt : Nat.card (range (p^N • f)) ≤ 1 := by
    have he : range (p^N • f) = ⊥ := by
      rw [range_eq_bot]
      apply LinearMap.ext
      intro x
      rw [LinearMap.smul_apply, ← map_smul]
      suffices e : p^N • x = 0 by rw [e, map_zero]; rfl
      funext i
      change p^N • x i = 0
      obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (x i)
      rw [← hz, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, smul_eq_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Finset.le_sup (f := c) (Finset.mem_univ i))) _
    simp [he]
  let := fin c
  let := fin t
  have bound (h : ℕ) (hN : h ≤ N) : Nat.card (range (p^h • f)) ≤ q ^ ∑ i, (a i - h) := by
    induction hN using Nat.decreasingInduction with
    | self => exact endpt.trans (Nat.one_le_pow _ _ hq)
    | of_succ h _ ih =>
      rw [difference, pow_add]
      refine le_trans (layer_bounds p f h _ ?_) (Nat.mul_le_mul_left _ ih)
      rcases nested hc ht h with e | e
      · left
        rw [depth_card hp, depth_card hp, difference, pow_add]
        simp only [a, lt_min_iff, and_iff_left_of_imp (e _), q]
      · right
        rw [depth_card hp, depth_card hp, difference, pow_add]
        simp only [a, lt_min_iff, and_iff_right_of_imp (e _), q]
  simpa [a, q] using bound 0 (Nat.zero_le _)

end Counting
section Transport
variable {S A B C D : Type*} [CommRing S] [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module S A] [Module S B] [Module S C] [Module S D]

private theorem transport_card (e : A ≃ₗ[S] C) (g : B ≃ₗ[S] D) (f : C →ₗ[S] B) :
    Nat.card (range (g.toLinearMap.comp (f.comp e.toLinearMap))) = Nat.card (range f) := by
  rw [range_comp, range_comp, range_eq_top.mpr e.surjective, Submodule.map_top]
  exact Nat.card_congr (Submodule.equivMapOfInjective _ g.injective _).symm.toEquiv

public theorem transport (e : A ≃ₗ[S] C) (g : B ≃ₗ[S] D) {b : ℕ}
    (h : IsGreatest (Set.range fun f : C →ₗ[S] D => Nat.card (range f)) b) :
    IsGreatest (Set.range fun f : A →ₗ[S] B => Nat.card (range f)) b := by
  obtain ⟨⟨f,hf⟩,bound⟩ := h
  constructor
  · exact ⟨_, (transport_card e g.symm f).trans hf⟩
  · rintro _ ⟨m,rfl⟩
    exact bound ⟨_, transport_card e.symm g m⟩
end Transport

/-- The sharp image size for finite modules over a discrete valuation ring,
given cyclic presentations with weakly decreasing exponents. -/
public theorem dvr_maximum_image {S C P : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] (π : S) (hπ : Irreducible π) [Finite (S ⧸ Ideal.span {π})]
    [AddCommGroup C] [Module S C] [AddCommGroup P] [Module S P]
    {r : ℕ} {c t : Fin r → ℕ} (hc : Antitone c) (ht : Antitone t)
    (e : C ≃ₗ[S] Blocks π c) (g : P ≃ₗ[S] Blocks π t) :
    IsGreatest (Set.range fun f : C →ₗ[S] P => Nat.card (LinearMap.range f))
      (Nat.card (S ⧸ Ideal.span {π}) ^ ∑ i, min (c i) (t i)) := by
  have : Infinite S := ⟨fun h => IsDiscreteValuationRing.not_isField S (Finite.isField_of_domain S)⟩
  exact transport e g (local_maximum hπ.ne_zero inferInstance hc ht)

end FiniteImages
