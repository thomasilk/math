module

public import MathLab.CycleInterpolation

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

variable {ι : Type} {z : ι → ℂ} {K : Set ℂ} {x : ℂ}

/-- All the edges in this tuple form cycles. -/
structure Circuit (z : ι → ℂ) where
  next : Equiv.Perm ι
  edge : ∀ i, Step (z i) (z (next i))
  inj : Function.Injective z

/-- Satisfying the exponential chain rule on all pairs in K forces a derivation to kill K. -/
def Rigid (K : Set ℂ) : Prop :=
  ∀ d : Delta, (∀ t ∈ K, exp t ∈ K → d t - d (exp t) / exp t = 0) → ∀ t ∈ K, d t = 0

/-- We can move the tuple arbitrarily while keeping K fixed. -/
structure Good (z : ι → ℂ) (K : Set ℂ) : Prop where
  rigid : Rigid K
  assign : ∀ v : ι → ℂ, ∃ d : Delta, (∀ t ∈ K, d t = 0) ∧ ∀ i, d (z i) = v i

theorem Good.insert (g : Good z K) (h : ∀ d : Delta, (∀ t ∈ K, d t = 0) → d x = 0) :
    Good z (insert x K) := by
  constructor
  · intro d hd
    have hh := g.rigid d fun t ht he => hd t (Set.mem_insert_of_mem _ ht)
      (Set.mem_insert_of_mem _ he)
    exact Set.forall_mem_insert.mpr ⟨h d hh, hh⟩
  · intro v
    obtain ⟨d, hh, hv⟩ := g.assign v
    exact ⟨d, Set.forall_mem_insert.mpr ⟨h d hh, hh⟩, hv⟩

/-- A tuple on which every vector can be realized by a derivation and the
logarithmic derivative is obtained by an invertible linear operation. -/
structure Coordinates (z : ι → ℂ) where
  transform : Module.End ℂ (ι → ℂ)
  formula : ∀ (d : Delta) i, transform (d ∘ z) i = d (z i) - d (exp (z i)) / exp (z i)
  onto : Function.Surjective ((LinearMap.id : Module.End ℂ (ι → ℂ)) - transform)
  full : ∀ v, v ∈ values z

def Circuit.coordinates [Finite ι] (c : Circuit z) (hd : Discrepancy) : Coordinates z where
  transform := update z c.next
  formula := update_deriv c.edge
  full := freedom hd c.edge (c.inj.comp c.next.injective)
  onto := by
    intro w
    refine ⟨fun j => w (c.next.symm j) * z j, ?_⟩
    funext i
    rw [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, update_apply, sub_sub_cancel]
    rw [Equiv.symm_apply_apply, mul_div_cancel_right₀ _ (c.edge i).ne]

namespace Coordinates
variable [Finite ι] (c : Coordinates z) (hd : Discrepancy)
include c

omit [Finite ι] in
theorem empty : Good z ∅ where
  rigid _ _ _ h := h.elim
  assign v := by
    obtain ⟨d, hh⟩ := c.full v
    exact ⟨d, fun _ h => h.elim, hh⟩

omit [Finite ι] in
theorem rate_eq (e : Delta) (i : ι) :
    rate e (z i) = (((LinearMap.id : Module.End ℂ (ι → ℂ)) - c.transform) (e ∘ z)) i := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, c.formula]
  change e (exp (z i)) / exp (z i) = e (z i) - (e (z i) - _)
  rw [sub_sub_cancel]

include hd

theorem injective : Function.Injective c.transform := by
  apply LinearMap.injective_iff_surjective.mpr
  intro v
  obtain ⟨e, he⟩ := c.full v
  obtain ⟨d, hh⟩ := hd e.toLinearMap.toAddMonoidHom
  refine ⟨d ∘ z, funext fun i => ?_⟩
  exact (c.formula d i).trans ((hh (z i)).trans (he i))

theorem recover (v : ι → ℂ) (d : Delta)
    (h : ∀ i, d (z i) - d (exp (z i)) / exp (z i) = c.transform v i) :
    ∀ i, d (z i) = v i := by
  have he : c.transform (d ∘ z) = c.transform v :=
    funext fun i => (c.formula d i).trans (h i)
  exact congrFun (c.injective hd he)

/-- To freeze a new exponential, prescribe the discrepancy by a derivation on the old set. -/
theorem append_exp (g : Good z K) (hx : x ∈ K) : Good z (insert (exp x) K) := by
  constructor
  · intro d h
    have hh := g.rigid d fun t ht he => h t (Set.mem_insert_of_mem _ ht)
      (Set.mem_insert_of_mem _ he)
    refine Set.forall_mem_insert.mpr ⟨?_, hh⟩
    have hp := h x (Set.mem_insert_of_mem _ hx) (Set.mem_insert _ _)
    simpa [hh x hx, div_eq_zero_iff, exp_ne_zero] using hp
  · intro v
    obtain ⟨e, he, hv⟩ := g.assign (c.transform v)
    obtain ⟨d, hh⟩ := hd e.toLinearMap.toAddMonoidHom
    change ∀ t, d t - d (exp t) / exp t = e t at hh
    have hk := g.rigid d fun t ht _ => (hh t).trans (he t ht)
    refine ⟨d, Set.forall_mem_insert.mpr ⟨?_, hk⟩,
      c.recover hd v d (fun i => (hh (z i)).trans (hv i))⟩
    simpa [hk x hx, he x hx, div_eq_zero_iff, exp_ne_zero] using hh x

/-- To freeze any logarithm, prescribe the logarithmic derivative on the old set. -/
theorem append_log (g : Good z K) (hx : exp x ∈ K) : Good z (insert x K) := by
  constructor
  · intro d h
    have hh := g.rigid d fun t ht he => h t (Set.mem_insert_of_mem _ ht)
      (Set.mem_insert_of_mem _ he)
    refine Set.forall_mem_insert.mpr ⟨?_, hh⟩
    have hp := h x (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hx)
    simpa [hh _ hx] using hp
  · intro v
    obtain ⟨w, hw⟩ := c.onto (c.transform v)
    obtain ⟨e, he, hv⟩ := g.assign w
    obtain ⟨d, hh⟩ := hd (rate e)
    have hk := g.rigid d fun t _ ht => (hh t).trans (by
      change e (exp t) / exp t = 0
      rw [he _ ht, zero_div])
    refine ⟨d, Set.forall_mem_insert.mpr ⟨?_, hk⟩, c.recover hd v d ?_⟩
    · have hp := hh x
      change _ = e (exp x) / exp x at hp
      simpa [hk _ hx, he _ hx] using hp
    · intro i
      have hval : e ∘ z = w := funext hv
      rw [hh, c.rate_eq, hval, hw]

end Coordinates

end MathLab.ExpCycle

