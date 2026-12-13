module
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Associated
import FiniteImages.Lucas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A single sequence for the height lower bound and the unbounded critical defect. -/

open UniqueFactorizationMonoid
namespace FiniteImages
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

private theorem one_positive (a : Fin (n+1) → ℤ) (h : 0 < a 0) (neg : ∀ i : Fin n, a i.succ < 0)
    (unit : ∃ i, (a i).natAbs = 1) (zero : ∑ i, a i = 0) : Admissible a := by
  refine ⟨Fin.cases h.ne' (fun i => (neg i).ne), ?_, zero, ?_⟩
  · obtain ⟨i,hi⟩ := unit
    apply Nat.dvd_one.mp
    simpa only [hi] using Finset.gcd_dvd (f := fun j => (a j).natAbs) (Finset.mem_univ i)
  have hh (S : Finset (Fin (n+1))) (ne : S.Nonempty) (out : 0 ∉ S) : ∑ i ∈ S, a i < 0 := by
    apply Finset.sum_neg _ ne
    exact Fin.cases (fun h => (out h).elim) (fun i _ => neg i)
  intro S ne proper he
  by_cases mem : 0 ∈ S
  · have hn : Sᶜ.Nonempty := by simpa [Finset.nonempty_iff_ne_empty] using proper
    have ht := hh Sᶜ hn (by simpa)
    have eq := Finset.sum_compl_add_sum S a
    omega
  · exact (hh S ne mem).ne he

private theorem dyadic (j : ℕ) : ∃ w : ℕ, 0 < w ∧ 2^(2*3^j) = 3^(j+1)*w + 1 := by
  induction j with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ j ih =>
    obtain ⟨w,hw,e⟩ := ih
    refine ⟨w + 3^(j+1)*w^2 + 3^(2*j+1)*w^3, by positivity, ?_⟩
    rw [pow_succ 3 j, ← mul_assoc, pow_mul, e]
    ring

variable {m : ℕ}
private def family (a : Fin (m+1) → ℕ) (x : ℕ) : Fin (m+3) → ℤ :=
  Fin.cons (α := fun _ => ℤ) (↑((x+1)^(2*m+1) : ℕ))
    (Fin.cons (α := fun _ => ℤ) (-↑(x^(2*m+1)))
      (fun i => -↑(a i * ((x+1)*x) ^ (i : ℕ))))

private theorem good (a : Fin (m+1) → ℕ) (ha : a 0 = 1) (pa : ∀ i, 0 < a i)
    {x : ℕ} (hx : 0 < x)
    (eq : (x+1)^(2*m+1) = x^(2*m+1) + ∑ i, a i * ((x+1)*x) ^ (i : ℕ)) :
    Admissible (family a x) := by
  apply one_positive
  · simp [family]
  · intro i
    rw [family, Fin.cons_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      exact neg_neg_of_pos (by positivity)
    · rw [Fin.cons_succ]
      have := pa j
      exact neg_neg_of_pos (by positivity)
  · exact ⟨(0 : Fin (m+1)).succ.succ, by rw [family, Fin.cons_succ, Fin.cons_succ]; simp [ha]⟩
  · rw [Fin.sum_univ_succ]
    simp only [family, Fin.cons_zero, Fin.cons_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, eq, Nat.cast_add, Nat.cast_sum, Finset.sum_neg_distrib]
    ring

private theorem rad_bound (a : Fin (m+1) → ℕ) (pa : ∀ i, 0 < a i)
    {x w j k : ℕ} (hw : 0 < w) (ht : x+1 = 2^k) (hx : x = 3^(j+1)*w) :
    radical (∏ i, (family a x i).natAbs) * 3^j ≤ ((∏ i, a i) * 2) * (x+1) := by
  let B := ∏ i, a i
  have pb : 0 < B := Finset.prod_pos (fun i _ => pa i)
  have pos : 0 < B*2*(3*w) := by positivity
  suffices hd : radical (∏ i, (family a x i).natAbs) ∣ B*2*(3*w) by
    calc
      _ ≤ B*2*(3*w)*3^j := Nat.mul_le_mul_right _ (Nat.le_of_dvd pos hd)
      _ = B*2*x := by rw [hx]; ring
      _ ≤ B*2*(x+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  apply (Nat.radical_dvd_iff pos.ne').mpr
  intro p hp
  obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp hp
  refine Nat.mem_primeFactors.mpr ⟨pp,?_,pos.ne'⟩
  have left (e : p ∣ x+1) : p ∣ B*2*(3*w) := by
    rw [ht] at e
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pp.dvd_of_dvd_pow e) _) _
  have right (e : p ∣ x) : p ∣ B*2*(3*w) := by
    rw [hx, pp.dvd_mul] at e
    exact dvd_mul_of_dvd_right (pp.dvd_mul.mpr (e.imp_left pp.dvd_of_dvd_pow)) _
  obtain ⟨i,_,di⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
  revert di
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [family, Fin.cons_zero, Int.natAbs_natCast]
    exact fun e => left (pp.dvd_of_dvd_pow e)
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp only [family, Fin.cons_succ, Fin.cons_zero, Int.natAbs_neg, Int.natAbs_natCast]
      exact fun e => right (pp.dvd_of_dvd_pow e)
    · simp only [family, Fin.cons_succ, Int.natAbs_neg, Int.natAbs_natCast]
      intro e
      rcases pp.dvd_mul.mp e with d | d
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (d.trans (Finset.dvd_prod_of_mem a (Finset.mem_univ l))) _) _
      · exact (pp.dvd_mul.mp (pp.dvd_of_dvd_pow d)).elim left right

private theorem heights (a : Fin (m+1) → ℕ) (pa : ∀ i, 0 < a i)
    {x w j k : ℕ} (hw : 0 < w) (ht : x+1 = 2^k) (hx : x = 3^(j+1)*w) :
    (↑(2*m+1 : ℕ) : ℝ) * Real.log (↑(x+1 : ℕ)) ≤ H (family a x) ∧
    P (family a x) + j * Real.log 3 ≤
      Real.log (↑((∏ i, a i) * 2 : ℕ)) + Real.log (↑(x+1 : ℕ)) := by
  constructor
  · rw [← Real.log_pow, ← Nat.cast_pow]
    apply Real.log_le_log (by positivity)
    apply Nat.cast_le.mpr
    simpa only [family, Fin.cons_zero, Int.natAbs_natCast] using
      Finset.le_sup (f := fun i => (family a x i).natAbs) (Finset.mem_univ 0)
  · let R := radical (∏ i, (family a x i).natAbs)
    let B := (∏ i, a i) * 2
    have pb : 0 < B := Nat.mul_pos (Finset.prod_pos fun i _ => pa i) (by decide)
    have pr : 0 < R := Nat.radical_pos _
    have d : (R : ℝ) * 3^j ≤ (B : ℝ) * ↑(x+1 : ℕ) := by
      exact_mod_cast rad_bound a pa hw ht hx
    have e := Real.log_le_log (by positivity) d
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity)] at e
    exact e

/-- No additive constant works at slope 2n − 5, even for fixed n. -/
public theorem browkin_brzezinski_critical_slope_unbounded (n : ℕ) (hn : 3 ≤ n) (M : ℝ) :
    ∃ a : Fin n → ℤ, Admissible a ∧ H a - (2 * (n : ℝ) - 5) * P a > M := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨a,ha,pa,eq⟩ := lucas_coefficients m
  let L := Real.log (↑((∏ i, a i)*2 : ℕ))
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt ((max M 0 + L) / Real.log 3)
  obtain ⟨w,hw,e⟩ := dyadic j
  let x := 3^(j+1)*w
  obtain ⟨h,b⟩ := heights a pa hw e.symm rfl
  refine ⟨family a x, good a ha pa (by unfold x; positivity) (eq x), ?_⟩
  let s : ℝ := ↑(2*m+1 : ℕ)
  have hs : 1 ≤ s := by unfold s; norm_cast; omega
  have hh : 2 * ((m+3 : ℕ) : ℝ) - 5 = s := by unfold s; push_cast; ring
  rw [hh]
  have gap : max M 0 < Real.log (↑(x+1 : ℕ)) - P (family a x) := by
    have := (div_lt_iff₀ h3).mp hj
    unfold L at this
    unfold x
    linarith
  calc
    M ≤ max M 0 := le_max_left _ _
    _ ≤ s * max M 0 := le_mul_of_one_le_left (le_max_right _ _) hs
    _ < s * (Real.log (↑(x+1 : ℕ)) - P (family a x)) :=
      mul_lt_mul_of_pos_left gap (by linarith)
    _ ≤ _ := by rw [mul_sub]; exact sub_le_sub h le_rfl

/-- Arbitrarily high primitive tuples above every smaller slope. -/
public theorem browkin_brzezinski_general_lower (n : ℕ) (hn : 3 ≤ n) (η : ℝ) (hη : 0 < η)
    (M : ℝ) : ∃ a : Fin n → ℤ, Admissible a ∧ H a > M ∧ H a > (2 * (n : ℝ) - 5 - η) * P a := by
  obtain ⟨a,ha,h⟩ := browkin_brzezinski_critical_slope_unbounded n hn (max M 0)
  have hp : 0 ≤ P a := Real.log_nonneg (by norm_cast; exact Nat.radical_pos _)
  have hs : 0 ≤ 2 * (n : ℝ) - 5 := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  refine ⟨a,ha,?_,?_⟩
  · linarith [mul_nonneg hs hp, le_max_left M 0]
  · linarith [mul_nonneg hη.le hp, le_max_right M 0]

end FiniteImages
