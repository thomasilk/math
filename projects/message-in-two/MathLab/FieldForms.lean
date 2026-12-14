module

public import MathLab.FieldProjective

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {J ι : Type} {x : J → ℂ} {z : ι → ℂ}

/-- All partial derivatives exist simultaneously with the whole base field fixed. -/
theorem partial_at [Finite J] [DecidableEq J] (hd : Discrepancy)
    (hx : ∀ i, x i ∈ W) (hi : AlgebraicIndependent Liouvillian x) (j : J) :
    ∃ d : fixed, ∀ i, d.val (x i) = if i = j then 1 else 0 := by
  obtain ⟨s,hs,h⟩ := join_logs x hx
  obtain ⟨f,hf,hv⟩ := (affine hi).assign (fun i => if i = j then 1 else 0)
  obtain ⟨d,hz⟩ := hs.match_values hd f hf
  exact ⟨d,fun i => (hz _ (h i)).trans (hv i)⟩

/-- An affine form over the elementary field. -/
def linearForm [Fintype J] (x : J → ℂ) (k : Liouvillian) (c : J → Liouvillian) : ℂ :=
  (k : ℂ) + ∑ j, (c j : ℂ) * x j

variable [Fintype J]

theorem linearForm_mem (hx : ∀ i, x i ∈ W) (k : Liouvillian) (c : J → Liouvillian) :
    linearForm x k c ∈ A :=
  A.add_mem (elementary_A k.property) (A.sum_mem (fun j _ =>
    A.mul_mem (elementary_A (c j).property) (W_mem_A (hx j))))

theorem linearForm_derivative [DecidableEq J] (d : fixed) {j : J}
    (hd : ∀ i, d.val (x i) = if i = j then 1 else 0)
    (k : Liouvillian) (c : J → Liouvillian) :
    d.val (linearForm x k c) = c j := by
  rw [linearForm, map_add, fixed_apply d k.property, zero_add, map_sum,
    Finset.sum_eq_single j]
  · rw [d.val.leibniz,hd,ite_eq_left rfl,fixed_apply d (c j).property,smul_zero,
      add_zero,smul_eq_mul,mul_one]
  · intro i _ hi
    rw [d.val.leibniz,hd,ite_eq_right hi,fixed_apply d (c i).property,smul_zero,smul_zero,zero_add]
  · simp

/-- Distinct affine hyperplanes give independent logarithms. An arbitrary
nonzero rescaling of the same equation defines the same hyperplane. -/
theorem hyperplanes (hd : Discrepancy) (hx : ∀ i, x i ∈ W)
    (hi : AlgebraicIndependent Liouvillian x) (k : ι → Liouvillian) (c : ι → J → Liouvillian)
    (nc : ∀ i, ∃ j, c i j ≠ 0)
    (distinct : ∀ i l, ∀ b : Liouvillian, (∀ j, c i j = b * c l j) → k i = b * k l → i = l)
    (he : ∀ i, exp (z i) = linearForm x (k i) (c i)) :
    AlgebraicIndependent Liouvillian z := by
  classical
  apply projective hd (fun i => he i ▸ linearForm_mem hx _ _)
  · intro i l hil hu
    let b : Liouvillian := ⟨_,hu⟩
    have hu' : exp (z i) = (b : ℂ) * exp (z l) :=
      (div_eq_iff (exp_ne_zero _)).mp rfl
    rw [he i, he l] at hu'
    have hc (j : J) : c i j = b * c l j := by
      obtain ⟨d,dh⟩ := partial_at hd hx hi j
      have hh := congrArg d.val hu'
      rw [linearForm_derivative d dh,d.val.leibniz,fixed_apply d b.property,
        smul_zero,add_zero,linearForm_derivative d dh,smul_eq_mul] at hh
      exact Subtype.ext hh
    apply hil (distinct i l b hc ?_)
    apply Subtype.ext
    unfold linearForm at hu'
    rw [mul_add,Finset.mul_sum] at hu'
    have eq (j : J) : (c i j : ℂ) * x j = (b : ℂ) * ((c l j : ℂ) * x j) := by
      rw [hc, IntermediateField.coe_mul,mul_assoc]
    simp_rw [eq] at hu'
    exact add_right_cancel hu'
  · intro i
    obtain ⟨j,hj⟩ := nc i
    obtain ⟨d,h⟩ := partial_at hd hx hi j
    have h' (l : ι) : d.val (exp (z l)) = c l j := by
      rw [he l,linearForm_derivative d h]
    refine ⟨d,fun l => h' l ▸ (c l j).property,?_⟩
    rw [h' i]
    exact fun hh => hj (Subtype.ext hh)

end MathLab.ClosedTuples

