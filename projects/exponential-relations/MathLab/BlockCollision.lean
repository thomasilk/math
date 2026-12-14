module

public import MathLab.BlockOffset

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Form
variable (p : Form I) (q : Form J)

theorem finite : p.vertices.Finite :=
  (Set.finite_range p.z).insert _

/-- Reordering and changing which term is called the constant correspond
to a single translation of the set of exponent vectors, including zero. -/
def equivalent : Prop :=
  ∃ w : ℂ, (fun x => x + w) '' p.vertices = q.vertices

theorem translates (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (ht : p.t ∉ K) (hq : q.t ∉ K)
    (h : ∀ j, q.z j ∈ p.enlarge M) (g : ∀ i, p.z i ∈ q.enlarge M) :
    ∃ w : ℂ, (fun x => x + w) '' p.vertices ⊆ q.vertices := by
  obtain ⟨w,hw,h1⟩ := p.translate_up_to_logs q hd r hk ht hq h g
  choose y hy he using h1
  have h2 := p.remove_offsets q hd r hk hq g hw y hy he
  refine ⟨w,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with (rfl|⟨i,rfl⟩)
  · simpa
  change p.z i + w ∈ _
  rw [h2]
  exact hy _

/-- The only new solutions introduced in the extension are translations
and permutations of the original one. -/
theorem collision (hd : Discrepancy) (r : Rigid M K) (hk : Full K)
    (ht : p.t ∉ K) (hq : q.t ∉ K) (he : q.t ∈ p.extend K) :
    p.equivalent q := by
  obtain ⟨h,g⟩ := p.mutual_inputs q hd r hk ht hq he
  obtain ⟨w,hu⟩ := p.translates q hd r hk ht hq h g
  obtain ⟨v,hv⟩ := q.translates p hd r hk hq ht g h
  refine ⟨w,Set.eq_of_subset_of_ncard_le hu ?_ q.finite⟩
  have hh := Set.ncard_le_ncard hv p.finite
  rw [Set.ncard_image_of_injective _ (add_left_injective _)] at hh ⊢
  exact hh

theorem vertex_alg {x : ℂ} (h : x ∈ p.vertices) :
    IsAlgebraic (Algebra.adjoin ℚ ({p.t} : Set ℂ)) x := by
  rcases h with (rfl | ⟨i,rfl⟩)
  · exact isAlgebraic_zero
  exact p.curve i

/-- The reverse obstruction uses only ordinary algebraic dependence. -/
theorem equivalent_alg (he : p.equivalent q) :
    IsAlgebraic (Algebra.adjoin ℚ ({q.t} : Set ℂ)) p.t := by
  obtain ⟨w,hw⟩ := he
  have h1 : w ∈ q.vertices := by rw [← hw];exact ⟨0,p.zero_mem,zero_add w⟩
  have h2 : p.t + w ∈ q.vertices := by rw [← hw]; exact ⟨p.t,p.vertex p.k,rfl⟩
  have h3 := (q.vertex_alg h2).sub (q.vertex_alg h1)
  rw [add_sub_cancel_right] at h3
  exact h3

end Form
end MathLab.Blocks

