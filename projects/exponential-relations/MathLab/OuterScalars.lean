module

public import MathLab.DepthUnion
public import MathLab.FieldPowers

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


variable {J K : IntermediateField ℚ ℂ} {x : ℂ} {P Q : ℂ[X]}

/-- Coefficients in K, without changing the ambient polynomial ring. -/
def Over (K : IntermediateField ℚ ℂ) (P : ℂ[X]) : Prop :=
  ∃ p : Polynomial K, p.map (algebraMap K ℂ) = P

theorem numbers_le (h : Full K) : Numbers ≤ K :=
  fun x hx => h x ((mem_algebraicClosure_iff.mp hx).tower_top (L := K))

namespace Over

theorem const (h : x ∈ K) : Over K (C x) :=
  ⟨C (⟨x,h⟩ : K),map_C _⟩

theorem var (K : IntermediateField ℚ ℂ) : Over K X :=
  ⟨X,map_X _⟩

theorem add (h : Over K P) (g : Over K Q) : Over K (P+Q) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := g
  exact ⟨p+q,Polynomial.map_add _⟩

theorem mul (h : Over K P) (g : Over K Q) : Over K (P*Q) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := g
  exact ⟨p*q,Polynomial.map_mul _⟩

theorem compose (h : Over K P) (g : Over K Q) : Over K (P.comp Q) := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := g
  exact ⟨p.comp q,Polynomial.map_comp _ _ _⟩

theorem deriv (h : Over K P) : Over K (derivative P) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨derivative p,(derivative_map _ _).symm⟩

theorem mono (h : Over J P) (hj : J ≤ K) : Over K P := by
  obtain ⟨p,rfl⟩ := h
  refine ⟨p.map (IntermediateField.inclusion hj).toRingHom,?_⟩
  rw [Polynomial.map_map]
  rfl

theorem eval_mem (h : Over K P) (hx : x ∈ K) : P.eval x ∈ K := by
  obtain ⟨p,rfl⟩ := h
  let u : K := ⟨x,hx⟩
  change (p.map (algebraMap K ℂ)).eval ((algebraMap K ℂ) u) ∈ K
  rw [Polynomial.eval_map,eval₂_at_apply]
  exact (p.eval u).property

theorem eq_of_eval (h : Over K P) (g : Over K Q) (hk : Full K) (hx : x ∉ K)
    (he : P.eval x = Q.eval x) : P = Q := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := g
  have ht : Transcendental K x := fun a => hx (hk x a)
  rw [eval_map_algebraMap,eval_map_algebraMap] at he
  rw [transcendental_iff_injective.mp ht he]

theorem alg_zero (h : Over Numbers P) {d : Delta} (hx : d x = 0) :
    d (P.eval x) = 0 := by
  have hh : Numbers ≤ constants d :=
    fun _ hy => algebraic_zero d (mem_algebraicClosure_iff.mp hy)
  exact (h.mono hh).eval_mem (show x ∈ constants d from hx)

end Over

end MathLab.Outer

