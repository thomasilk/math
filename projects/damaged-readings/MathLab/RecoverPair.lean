module

public import MathLab.RecoverBase

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

/-- Orthogonality for the ordinary bilinear dot product over any field. -/
def perp (U : Space K I) : Space K I :=
  U.dualAnnihilator.map (dotProductEquiv K I).symm.toLinearMap

def tests (W : Reports K I) : Reports K I := fun x => perp (W x)

variable {s : Finset K} {W : Reports K I} {U V : Space K I}
  {r : I → ℤ} {d e : ℤ} {y : K}

theorem mem_perp {x : I → K} :
    x ∈ perp U ↔ ∀ v ∈ U, ∑ i, x i * v i = 0 := by
  rw [perp,Submodule.mem_map_equiv]
  exact Submodule.mem_dualAnnihilator _

theorem perp_dim (U : Space K I) : finrank K U + finrank K (perp U) = Fintype.card I := by
  rw [perp, LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, finrank_pi]

theorem perp_perp (U : Space K I) : perp (perp U) = U := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · intro v hv
    refine mem_perp.mpr fun x hx => ?_
    simpa only [mul_comm] using (mem_perp.mp hx v hv)
  · have a := perp_dim U
    have b := perp_dim (perp U)
    omega

theorem perp_anti (h : U ≤ V) : perp V ≤ perp U := by
  intro x hx
  exact mem_perp.mpr fun v hv => mem_perp.mp hx v (h hv)

theorem perp_swap : U ≤ perp V ↔ V ≤ perp U := by
  constructor <;> intro h <;> simpa only [perp_perp] using perp_anti h

/-- Outside a short list of sites, a column and a check row agree.
If agreement beats their combined allowances they pair to zero everywhere. -/
theorem root_test (s : Finset K) {f g : Curve K I}
    (hf : ∀ i, within (f i) (d + r i)) (hg : ∀ i, within (g i) (e + (-r) i))
    (h : ∀ x ∈ s, ∑ i, atPoint x g i * atPoint x f i = 0)
    (hen : d + e < s.card) :
    ∑ i, g i * f i = 0 := by
  let p := ∑ i, g i * f i
  have bound : within p (d+e) := by
    rw [within_iff]
    refine Submodule.sum_mem _ fun i _ => (within_iff _ _).mp ?_
    exact ((hg i).mul (hf i)).mono (by rw [Pi.neg_apply]; omega)
  rcases bound with hh|hh
  · exact hh
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s
  · intro x hx
    simpa only [p, eval_finsetSum, eval_mul, atPoint_apply] using h x hx
  · omega

theorem sound (h : d + e < s.card) :
    window s (tests W) (-r) y e ≤ perp (window s W r y d) := by
  intro z hz
  obtain ⟨g,hg,hw,rfl⟩ := mem_window.mp hz
  apply mem_perp.mpr
  intro v hv
  obtain ⟨f,hf,hw',rfl⟩ := mem_window.mp hv
  have he := root_test s hf hg (fun x hx => mem_perp.mp (hw x hx) _ (hw' x hx)) h
  simpa only [atPoint_apply, eval_finsetSum, eval_mul, eval_zero] using
    congrArg (Polynomial.eval y) he

/-- The extra directions at a measured site are also orthogonal. Allowing a
single exception lowers the available degree by the same one. -/
theorem fiber_sound (h : d + e < s.card) :
    fiber s (tests W) (-r) y e ≤ perp (fiber s W r y d) := by
  have hc : s.card ≤ (s.erase y).card + 1 := by
    by_cases hx : y ∈ s
    · exact le_of_eq (card_erase_add_one hx).symm
    · rw [erase_eq_of_notMem hx]
      omega
  unfold fiber
  refine sup_le (perp_swap.mpr (sup_le (perp_swap.mp (sound h)) ?_)) ?_
  · apply perp_swap.mp
    exact (loosen y).trans (sound (by omega))
  · have hw : window s W r y d ⊔ window (s.erase y) W r y (d-1) ≤ window (s.erase y) W r y d :=
      sup_le (loosen y) (mono _ _ _ _ (by omega))
    exact (sound (s := s.erase y) (W := W) (r := r) (d := d) (by omega)).trans (perp_anti hw)

theorem joint_rank (h : d + e < s.card) :
    finrank K (fiber s W r y d) + finrank K (fiber s (tests W) (-r) y e) ≤
      Fintype.card I :=
  (Nat.add_le_add_left (Submodule.finrank_mono (fiber_sound h)) _).trans_eq (perp_dim _)

end MathLab.Recovery


