module

public import MathLab.TwinBranch

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


namespace Branch

theorem point_ne (hd : Discrepancy) (p : Branch) : p.point ≠ 0 :=
  fun h => nonzero hd p (congrArg Subtype.val h)

theorem coeff_pin (hd : Discrepancy) {p q : Branch} {a c : Numbersˣ} {b d : Numbers}
    (h : coeff p a b = coeff q c d) :
    p.value = q.value ∧ a = c ∧ b = d := by
  have hp := point_ne hd p
  have hq := point_ne hd q
  have hv := DFunLike.congr_fun h p.point
  have h0 := DFunLike.congr_fun h 0
  have he : p.point = q.point := by
    by_contra hn
    simp [coeff,hp,hn] at hv
  refine ⟨congrArg Subtype.val he,Units.ext ?_,?_⟩
  · simpa [coeff,he,hq,Ne.symm hq] using hv
  · simpa [coeff,hp,hq] using h0

/-- No two distinct seeds or histories ever give the same value. -/
theorem injective (hd : Discrepancy) : Function.Injective value := by
  intro p
  induction p with
  | start t =>
    rintro (u|⟨q,a,b⟩) h
    · have he : (t : Numbers) = (u : Numbers) := Subtype.ext h
      rw [Units.ext he]
    · exact False.elim (outside hd (nonzero hd q) a b (h ▸ (t : Numbers).property))
  | step p a b ih =>
    rintro (t|⟨q,c,d⟩) h
    · exact False.elim (outside hd (nonzero hd p) a b (h.symm ▸ (t : Numbers).property))
    · have he : coeff p a b = coeff q c d :=
        faithful hd (by rw [eval_coeff,eval_coeff,h])
      obtain ⟨hp,rfl,rfl⟩ := coeff_pin hd he
      rw [ih hp]

end Branch

end MathLab.Towers

