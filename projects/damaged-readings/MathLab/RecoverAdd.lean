module

public import MathLab.RecoverLarge

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

namespace Motion

variable (A : Motion K I) {s : Finset K} {W : Reports K I} {r : I → ℤ}
    {y : K} {d : ℤ} {f g : Curve K I}

omit [Fintype I] in
theorem times (p : K[X]) (hf : f ∈ A.vectors) :
    (fun i => p * f i) ∈ A.vectors := by
  by_cases h : p = 0
  · simp [h]; exact A.vectors.zero_mem
  exact (A.cancel _ h _).mpr hf

/-- Adjoin one polynomial vector, including everything reachable
by exact division as well as multiplication and addition. -/
def extend (f : Curve K I) : Motion K I where
  vectors :=
    { carrier := {g | ∃ p q : K[X], p ≠ 0 ∧ (fun i => p*g i - q*f i) ∈ A.vectors}
      zero_mem' := ⟨1,0,one_ne_zero,by simp; exact A.vectors.zero_mem⟩
      add_mem' := by
        rintro g h ⟨p,q,hp,hg⟩ ⟨u,v,hu,hh⟩
        refine ⟨p*u,u*q+p*v,mul_ne_zero hp hu,?_⟩
        have ht := A.vectors.add_mem (A.times u hg) (A.times p hh)
        convert ht using 1
        funext i
        simp only [Pi.add_apply,mul_add,add_mul,mul_sub, mul_assoc]
        rw [mul_left_comm u p,add_sub_add_comm]
      smul_mem' := by
        rintro c g ⟨p,q,hp,hg⟩
        refine ⟨p,C c*q,hp,?_⟩
        convert A.times (C c) hg using 1
        funext i
        simp only [Pi.smul_apply, Polynomial.smul_eq_C_mul, mul_sub,mul_assoc,mul_left_comm p (C c)] }
  cancel := by
    intro a ha g
    constructor
    · rintro ⟨p,q,hp,hg⟩
      exact ⟨p*a,q,mul_ne_zero hp ha,by simpa only [mul_assoc] using hg⟩
    · rintro ⟨p,q,hp,hg⟩
      refine ⟨p,a*q,hp,?_⟩
      convert A.times a hg using 1
      funext i
      simp only [mul_sub,mul_assoc,mul_left_comm p a]

omit [Fintype I] in
theorem subset_extend (f : Curve K I) : A.vectors ≤ (A.extend f).vectors :=
  fun g hg => ⟨1,0,one_ne_zero,by simpa using hg⟩

omit [Fintype I] in
theorem new_direction (f : Curve K I) : f ∈ (A.extend f).vectors :=
  ⟨1,1,one_ne_zero,by simp; exact A.vectors.zero_mem⟩

end Motion

end MathLab.Recovery

