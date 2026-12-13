module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

/-! Multiplication duality over any field for a finite index type. -/

namespace FiniteImages

/-- If U lies strictly inside the sum-zero space and coordinatewise
multiplication by every annihilator preserves U, a single nonempty proper
subset sums to zero simultaneously on every member of U. -/
public theorem multiplication_duality {K ι : Type*} [Field K] [Fintype ι]
    (U : Submodule K (ι → K))
    (sumZero : ∀ x ∈ U, ∑ i, x i = 0)
    (proper : ∃ z : ι → K, (∑ i, z i) = 0 ∧ z ∉ U)
    (stable : ∀ u : ι → K, (∀ x ∈ U, ∑ i, u i * x i = 0) →
      ∀ y ∈ U, (fun i => u i * y i) ∈ U) :
    ∃ s : Finset ι, s.Nonempty ∧ s ≠ Finset.univ ∧ ∀ y ∈ U, ∑ i ∈ s, y i = 0 := by
  classical
  obtain ⟨z,hz,zout⟩ := proper
  obtain ⟨f,hf,hU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem zout inferInstance
  let u (i : ι) := f (Pi.single i 1)
  have rep (x : ι → K) : ∑ i, u i * x i = f x := by
    conv => rhs; rw [← Finset.univ_sum_single x, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold u
    rw [mul_comm, ← smul_eq_mul, ← map_smul]
    apply congrArg f
    ext j
    by_cases h : j = i
    · simp [h]
    · simp [Pi.single_eq_of_ne h]
  have dual (x) (hx : x ∈ U) : ∑ i, u i * x i = 0 := by
    rw [rep, ← Submodule.mem_bot K, ← hU]
    exact ⟨x,hx,rfl⟩
  have diff : ∃ i j, u i ≠ u j := by
    by_contra! h
    apply hf
    rw [← rep]
    cases isEmpty_or_nonempty ι with
    | inl => simp
    | inr hn =>
      obtain ⟨j⟩ := hn
      simp_rw [fun i => h i j, ← Finset.mul_sum, hz, mul_zero]
  obtain ⟨i,j,hij⟩ := diff
  have mul (S : Finset K) (y) (hy : y ∈ U) :
      (fun k => (∏ a ∈ S, (u k - a)) * y k) ∈ U := by
    induction S using Finset.induction_on with
    | empty => simpa using hy
    | @insert a S ha ih =>
      have h := U.sub_mem (stable u dual _ ih) (U.smul_mem a ih)
      convert h using 1
      ext k
      simp only [Finset.prod_insert ha, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  let s := Finset.univ.filter fun k => u k = u i
  refine ⟨s, ⟨i, by simp [s]⟩, ?_, ?_⟩
  · intro he
    have : j ∈ s := he.symm ▸ Finset.mem_univ j
    exact hij (Finset.mem_filter.mp this).2.symm
  intro y hy
  let S := (Finset.univ.image u).erase (u i)
  have nz : (∏ a ∈ S, (u i - a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm
  apply (mul_eq_zero.mp (show (∏ a ∈ S, (u i - a)) * (∑ k ∈ s, y k) = 0 from ?_)).resolve_left nz
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Eq.trans ?_ (sumZero _ (mul S y hy))
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : u k = u i
  · simp [h]
  · have hm : u k ∈ S := Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem u (Finset.mem_univ k)⟩
    rw [ite_eq_right h, Finset.prod_eq_zero hm (by simp), zero_mul]

end FiniteImages
