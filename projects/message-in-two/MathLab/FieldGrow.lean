module

public import MathLab.FieldForms

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι J : Type} {x : J → ℂ} {z : ι → ℂ}

/-- For each distinct pair of a parent and a shift, choose one logarithm.
This includes the case where a parent occurs more than once. -/
theorem grow [Finite J] (hd : Discrepancy) (hx : ∀ i, x i ∈ W)
    (hi : AlgebraicIndependent Liouvillian x) (p : ι → J) (a : ι → Liouvillian)
    (hdiff : Function.Injective (fun i => (p i,a i)))
    (he : ∀ i, exp (z i) = x (p i) + (a i : ℂ)) :
    AlgebraicIndependent Liouvillian z := by
  classical
  let _ := Fintype.ofFinite J
  let c (i : ι) (j : J) : Liouvillian := if p i = j then 1 else 0
  apply hyperplanes hd hx hi a c
  · intro i
    exact ⟨p i, by simp [c]⟩
  · intro i l b hc hk
    have hh := hc (p i)
    simp only [c,ite_eq_left rfl, mul_ite, mul_one, mul_zero] at hh
    by_cases h : p l = p i
    · have h1 : b = 1 := by simpa [h,eq_comm] using hh
      rw [h1,one_mul] at hk
      exact hdiff (Prod.ext h.symm hk)
    · simp [h] at hh
  · intro i
    rw [he,linearForm,add_comm,Finset.sum_eq_single (p i)]
    · simp [c]
    · intro j _ hj
      simp [c,Ne.symm hj]
    · simp

end MathLab.ClosedTuples

