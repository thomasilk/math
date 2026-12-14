module

public import MathLab.RecoverLoss
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

/-- The first ordinary derivative works in every characteristic, since a
single constraint was imposed at each of the distinct sample positions. -/
def jet (I : Type) (y : K) : Curve K I →ₗ[K] (I → K) :=
  (atPoint y).comp (LinearMap.pi fun i => (Polynomial.derivative (R := K)).comp (LinearMap.proj i))

omit [Fintype I] in
theorem jet_apply (y : K) (f : Curve K I) (i : I) :
    jet I y f i = (Polynomial.derivative (f i)).eval y := rfl

omit [Fintype I] in
theorem jet_shift (y : K) (f : Curve K I) :
    jet I y (shift I y f) = atPoint y f := by
  funext i
  rw [jet_apply, atPoint_apply]
  have hf : shift I y f i = (X-C y)*f i := rfl
  rw [hf]
  simp [derivative_mul]

omit [Fintype I] in
/-- To read out an unobserved or corrupted position, use the values and
the derivatives of solutions whose values vanish. No second solve is needed. -/
theorem readout (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (d : ℤ) :
    fiber s W r y d = window s W r y d ⊔
      (fits s W r d ⊓ LinearMap.ker (atPoint y) : Submodule K (Curve K I)).map (jet I y) := by
  have he : (jet I y).comp (shift I y) = (atPoint y : Curve K I →ₗ[K] (I → K)) :=
    LinearMap.ext (jet_shift y)
  rw [shift_kernel,← Submodule.map_comp,he]
  rfl

end MathLab.Recovery

