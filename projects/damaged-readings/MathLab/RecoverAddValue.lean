module

public import MathLab.RecoverAdd

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {y : K} {f g : Curve K I} {V : Space K I} {x : I → K}

def withLine (V : Space K I) (x : I → K) := V ⊔ Submodule.span K {x}

omit [Fintype I] in
theorem on_line (V : Space K I) (x : I → K) : x ∈ withLine V x :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))

theorem withLine_dim (hx : x ∉ V) : finrank K (withLine V x) = finrank K V + 1 := by
  have hn : x ≠ 0 := fun h => hx (h.symm ▸ V.zero_mem)
  have hd := (Submodule.disjoint_span_singleton' hn).mpr hx
  have he := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span K {x})
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hn] at he
  exact he

namespace Motion

variable {A : Motion K I}

omit [Fintype I] in
theorem reduce_row (hf : atPoint y f ∉ A.plane y)
    (p q : K[X]) (hp : p ≠ 0) (hh : (fun i => p*g i - q*f i) ∈ A.vectors) :
    atPoint y g ∈ withLine (A.plane y) (atPoint y f) := by
  have h : p.eval y • atPoint y g - q.eval y • atPoint y f ∈ A.plane y := by
    refine ⟨_,hh,?_⟩
    ext i
    simp
  by_cases hz : p.eval y = 0
  · have hv : q.eval y = 0 := by
      rw [hz,zero_smul, zero_sub] at h
      by_contra hn
      exact hf (((A.plane y).smul_mem_iff hn).mp ((A.plane y).neg_mem_iff.mp h))
    obtain ⟨p',ep⟩ := dvd_iff_isRoot.mpr (show IsRoot p y from hz)
    obtain ⟨q',eq⟩ := dvd_iff_isRoot.mpr (show IsRoot q y from hv)
    have hp' : p' ≠ 0 := by intro he; simp [ep,he] at hp
    have he : (fun i => p'*g i - q'*f i) ∈ A.vectors := by
      apply (A.cancel (X-C y) (X_sub_C_ne_zero y) _).mp
      simpa only [ep,eq,mul_sub,mul_assoc] using hh
    exact reduce_row hf p' q' hp' he
  · let B := withLine (A.plane y) (atPoint y f)
    apply (B.smul_mem_iff hz).mp
    have ht : _ ∈ B := Submodule.mem_sup_left h
    simpa using B.add_mem ht (B.smul_mem (q.eval y) (on_line _ _))
termination_by p.natDegree
decreasing_by
  rw [ep,natDegree_mul (X_sub_C_ne_zero y) hp',natDegree_X_sub_C]
  omega

omit [Fintype I] in
theorem extended_plane (hf : atPoint y f ∉ A.plane y) :
    (A.extend f).plane y = withLine (A.plane y) (atPoint y f) := by
  apply le_antisymm
  · rintro _ ⟨g,⟨p,q,hp,h⟩,rfl⟩
    exact reduce_row hf p q hp h
  exact sup_le (Submodule.map_mono (A.subset_extend f))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_,A.new_direction f,rfl⟩)

theorem extended_rank (hf : atPoint y f ∉ A.plane y) : (A.extend f).rank = A.rank+1 := by
  rw [← (A.extend f).rank_eq y,extended_plane hf,withLine_dim hf,A.rank_eq]

end Motion

end MathLab.Recovery

