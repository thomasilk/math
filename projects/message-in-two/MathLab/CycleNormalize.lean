module

public import MathLab.CycleDegrees

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

open Polynomial

/-- A canonical scale for polynomial edges. There may be arbitrarily
many diagrams, different polynomials and different degrees. -/
def normalized : Set ℂ := {x | x ∈ universePoints ∧ ∃ (y : ℂ) (p : Polynomial Numbers),
  y ∈ universePoints ∧ p.natDegree ≠ 0 ∧ exp (p.natDegree * x) = aeval y p}

variable {x y : ℂ} {p : Polynomial Numbers}

theorem point_nonzero (h : x ∈ universePoints) : x ≠ 0 := by
  obtain ⟨S,hS,hx⟩ := h
  exact hS.nonzero hx

theorem direction_nat {d : ℕ} (hd : d ≠ 0) (hx : x ≠ 0) :
    direction (d * x) = direction x := by
  apply direction_eq (mul_ne_zero (Nat.cast_ne_zero.mpr hd) hx)
  exact Submodule.mem_span_singleton.mpr ⟨(d : ℚ),by rw [Rat.smul_def,Rat.cast_natCast]⟩

/-- Once a degree is used to set the scale, the proportionality test
reduces to equality. -/
theorem normalized_unique (hd : Discrepancy) (hx : x ∈ normalized) (hy : y ∈ normalized)
    (h : x ∈ direction y) : x = y := by
  obtain ⟨hx,u,p,hu,hp,he⟩ := hx
  obtain ⟨hy,v,q,hv,hq,hf⟩ := hy
  have hn := point_nonzero hx
  have hm := point_nonzero hy
  have hh : direction (p.natDegree * x) = direction (q.natDegree * y) := by
    rw [direction_nat hp hn,direction_nat hq hm]
    exact direction_eq hn h
  have hk : (p.natDegree : ℂ) * x ∈ direction (q.natDegree * y) := by rw [← hh]; exact mem_direction _
  have hs := degree_test hd hu hv he hf (mul_ne_zero (Nat.cast_ne_zero.mpr hp) hn)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hq) hm) hp hq hk
  apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero (R := ℂ) |>.mpr hp) (Nat.cast_ne_zero.mpr hq))
  linear_combination hs

theorem normalized_independent (hd : Discrepancy) :
    AlgebraicIndependent Liouvillian (fun i : normalized => (i : ℂ)) := by
  apply (classification hd (fun i => i.property.1)).mpr
  intro i j hij hm
  exact hij (Subtype.ext (normalized_unique hd i.property j.property hm))

/-- If a new point has an incoming and an outgoing edge to old diagrams,
it joins their union. -/
theorem attach {u v : ℂ} (hu : u ∈ universePoints) (hv : v ∈ universePoints)
    (ha : Edge u x) (hb : Edge x v) : x ∈ universePoints := by
  obtain ⟨S,hS,hs⟩ := hu
  obtain ⟨T,hT,ht⟩ := hv
  have h := hS.union hT
  refine ⟨insert x (S ∪ T),⟨h.finite.insert _,?_,?_⟩,Set.mem_insert _ _⟩
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact ⟨v,Set.mem_insert_of_mem _ (.inr ht),hb⟩
    · obtain ⟨w,hw,e⟩ := h.out y hy'
      exact ⟨w,Set.mem_insert_of_mem _ hw,e⟩
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact ⟨u,Set.mem_insert_of_mem _ (.inl hs),ha⟩
    · obtain ⟨w,hw,e⟩ := h.back y hy'
      exact ⟨w,Set.mem_insert_of_mem _ hw,e⟩

theorem normalize (hx : x ∈ universePoints) (hy : y ∈ universePoints)
    (hp : p.natDegree ≠ 0) (h : exp x = aeval y p) :
    x / p.natDegree ∈ normalized := by
  have hn := point_nonzero hx
  have hd : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hm := div_ne_zero hn hd
  have he : p.natDegree * (x / p.natDegree) = x := mul_div_cancel₀ _ hd
  have hw : direction (x / p.natDegree) = direction x := by
    exact (direction_nat hp hm).symm.trans (congrArg direction he)
  refine ⟨?_,y,p,hy,hp,by rw [he,h]⟩
  obtain ⟨S,hS,hs⟩ := hx
  obtain ⟨w,hw',ha⟩ := hS.back _ hs
  apply attach (show w ∈ universePoints from ⟨S,hS,hw'⟩) hy (ha.replace hm hw)
  apply Edge.of_polynomials (p := X^p.natDegree) hm (point_nonzero hy) (by simp [hp]) hp
  rw [map_pow,aeval_X,← exp_nat_mul,he,h]

end MathLab.ExpCycle

