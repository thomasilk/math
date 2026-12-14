module

public import MathLab.FieldLines

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι : Type} {x y c : ℂ} {z : ι → ℂ}
local notation "F" => Liouvillian

/-- Two nonconstant logarithms of forms are either independent, or separated
by an elementary translation. In particular there is no other affine slope. -/
theorem affine_pair (hd : Discrepancy) (hx : exp x ∈ E) (hy : exp y ∈ E)
    (hu : x ∉ F) (hv : y ∉ F) (hc : c ∈ F) (he : x - c * y ∈ F) :
    x - y ∈ F := by
  by_contra hn
  let w (b : Bool) := if b then x else y
  have hw (i : Bool) : exp (w i) ∈ E := by cases i; exact hy; exact hx
  have hi : AlgebraicIndependent F w := by
    apply independent_differences hd hw
    · intro i
      cases i; exact hv; exact hu
    · intro i j h
      cases i <;> cases j
      · exact (h rfl).elim
      · intro hh
        exact hn (by rw [← neg_sub]; exact Liouvillian.neg_mem hh)
      · exact hn
      · exact (h rfl).elim
  obtain ⟨d,h⟩ := partial_at hd (fun i => (mem_W.mpr (E_A (hw i)))) hi true
  have h1 : d.val x = 1 := h true
  have h0 : d.val y = 0 := h false
  have hh := fixed_apply d he
  rw [map_sub,d.val.leibniz,h0,smul_zero,fixed_apply d hc,smul_zero,add_zero,sub_zero,h1] at hh
  exact one_ne_zero hh

/-- In a second round, append an elementary constant to a previous logarithm.
Now a constant ratio forces the arguments themselves to be equal. -/
theorem translates_equal (hd : Discrepancy) (hx : exp x ∈ E) (hy : exp y ∈ E)
    (hu : x ∉ F) (hv : y ∉ F) {a b : ℂ} (ha : a ∈ F) (hb : b ∈ F)
    (hc : c ∈ F) (he : x + a = c * (y + b)) : x + a = y + b := by
  have he' : x - c*y ∈ F := by
    rw [show x - c*y = c*b - a from by linear_combination he]
    exact Liouvillian.sub_mem (Liouvillian.mul_mem hc hb) ha
  have h := affine_pair hd hx hy hu hv hc he'
  have hc' : c = 1 := by
    by_contra hn
    have hh := Liouvillian.div_mem (Liouvillian.sub_mem h he') (Liouvillian.sub_mem hc
      Liouvillian.one_mem)
    apply hv
    refine Eq.mp (congrArg (fun t => t ∈ F) ?_) hh
    exact (div_eq_iff (sub_ne_zero.mpr hn)).mpr (by ring)
  rwa [hc',one_mul] at he

/-- At the second round there is a literal distinctness test on the arguments. -/
theorem translates (hd : Discrepancy) (x : ι → ℂ) (a : ι → F)
    (hx : ∀ i, exp (x i) ∈ E) (hu : ∀ i, x i ∉ F)
    (he : ∀ i, exp (z i) = x i + (a i : ℂ))
    (hi : Function.Injective (exp ∘ z)) : AlgebraicIndependent F z := by
  apply lines hd
  · intro i
    rw [he i]
    exact E.add_mem (W_E (mem_W.mpr (E_A (hx i)))) (F_E (a i).property)
  · intro i h
    apply hu i
    rw [he i] at h
    simpa using Liouvillian.sub_mem h (a i).property
  · intro i j hij hc
    apply hij
    apply hi
    have hh : exp (z i) = (exp (z i) / exp (z j)) * exp (z j) :=
      (div_eq_iff (exp_ne_zero _)).mp rfl
    change exp (z i) = exp (z j)
    rw [he i,he j] at hh hc ⊢
    exact translates_equal hd (hx i) (hx j) (hu i) (hu j) (a i).property (a j).property hc hh

end MathLab.ClosedTuples

