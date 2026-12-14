module

public import MathLab.TwinData
public import MathLab.TwinSums
public import MathLab.CodeScale

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


namespace Branch

theorem unit_ne (a : Numbersˣ) : ((a : Numbers) : ℂ) ≠ 0 :=
  fun h => a.ne_zero (Subtype.ext h)

theorem in_up (p : Branch) : value p ∈ up Numbers := by
  induction p with
  | start t => exact le_up _ (t : Numbers).property
  | step p a b ih =>
    exact (up Numbers).add_mem (mul_mem (le_up _ (a : Numbers).property) (up_closed ih))
      (le_up _ b.property)

theorem outside (hd : Discrepancy) {p : Branch} (hp : p.value ≠ 0)
    (a : Numbersˣ) (b : Numbers) : value (.step p a b) ∉ Numbers := by
  intro h
  have he : exp (value p) ∈ Numbers := by
    have hh : ((a : Numbers) : ℂ) * exp p.value ∈ Numbers := by
      simpa only [value,add_sub_cancel_right] using Numbers.sub_mem h b.property
    have h' := Numbers.div_mem hh (a : Numbers).property
    rwa [mul_div_cancel_left₀ _ (unit_ne a)] at h'
  obtain ⟨n,hn⟩ := mem_up.mp p.in_up
  exact hp (descend numbers_rigid hd hn he)

theorem nonzero (hd : Discrepancy) (p : Branch) : p.value ≠ 0 := by
  induction p with
  | start t => exact unit_ne t
  | step p a b ih => exact fun h => outside hd ih a b (h.symm ▸ zero_mem Numbers)

/-- A useful coefficient space indexed by actual numbers. -/
abbrev Point := up Numbers
def point (p : Branch) : Point := ⟨p.value,p.in_up⟩

def evaluate : (Point →₀ Numbers) →ₗ[Numbers] ℂ :=
  Finsupp.linearCombination Numbers (fun a : Point => exp (a : ℂ))

theorem faithful (hd : Discrepancy) : Function.Injective evaluate :=
  linear_exp hd (u := fun a : Point => (a : ℂ)) (fun a => a.property) Subtype.val_injective

def coeff (p : Branch) (a : Numbersˣ) (b : Numbers) : Point →₀ Numbers :=
  Finsupp.single p.point (a : Numbers) + Finsupp.single 0 b

theorem eval_coeff (p : Branch) (a : Numbersˣ) (b : Numbers) :
    evaluate (coeff p a b) = value (.step p a b) := by
  rw [evaluate,coeff,map_add,Finsupp.linearCombination_single,Finsupp.linearCombination_single]
  change _ + (b : ℂ) * exp 0 = _
  rw [exp_zero,mul_one]
  rfl

end Branch

end MathLab.Towers

