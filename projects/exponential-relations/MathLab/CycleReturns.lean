module

public import MathLab.CycleNetwork
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

open Function

/-- A finite return after any choice of algebraic rescalings. -/
def Returns (x : ℂ) : Prop :=
  ∃ (n : ℕ) (u : ℕ → ℂ), 0 < n ∧ u 0 = x ∧ u n = x ∧ ∀ k < n, Step (u k) (u (k+1))

theorem Returns.mem {x : ℂ} (h : Returns x) : x ∈ points := by
  obtain ⟨n, u, hn, h0, he, hs⟩ := h
  let S := u '' Set.Iio n
  have hx : u 0 ∈ S := ⟨0, hn, rfl⟩
  have hl : u n ∈ S := by rw [he, ← h0]; exact hx
  refine ⟨S, ⟨(Set.finite_Iio n).image u, ?_, ?_⟩, h0 ▸ hx⟩
  · rintro _ ⟨i, hi, rfl⟩
    change i < n at hi
    refine ⟨u (i+1), ?_, hs i hi⟩
    rcases Nat.eq_or_lt_of_le hi with h' | h'
    · change u i.succ ∈ S
      rwa [h']
    · exact ⟨i+1,h',rfl⟩
  · rintro _ ⟨i, hi, rfl⟩
    change i < n at hi
    cases i with
    | zero =>
      have hp : n-1 < n := by omega
      refine ⟨u (n-1), ⟨n-1, hp, rfl⟩, ?_⟩
      simpa only [Nat.sub_add_cancel hn, he, h0] using hs (n-1) hp
    | succ i =>
      have hp : i < n := by omega
      exact ⟨u i, ⟨i,hp,rfl⟩, hs i hp⟩

theorem mem_iff_return (hd : Discrepancy) (x : ℂ) : x ∈ points ↔ Returns x := by
  refine ⟨?_, Returns.mem⟩
  rintro ⟨S, h, hx⟩
  let := h.finite.to_subtype
  obtain ⟨c⟩ := h.circuit hd
  let y : S := ⟨x,hx⟩
  obtain ⟨n, hn, he⟩ := c.next.injective.mem_periodicPts y
  refine ⟨n, fun i => (c.next^[i] y : S), hn, rfl, congrArg Subtype.val he, ?_⟩
  intro i _
  change Step (c.next^[i] y : S) (c.next^[i.succ] y : S)
  rw [iterate_succ_apply']
  exact c.edge _

theorem scaled_step {a : ℂ} (ha : IsAlgebraic ℚ a) (hn : a ≠ 0) (x : ℂ) :
    Step x (a * exp x) :=
  ⟨a⁻¹, IsAlgebraic.inv_iff.mpr ha, (inv_mul_cancel_left₀ hn (exp x)).symm⟩

theorem periodic_mem {f : ℂ → ℂ} (hf : ∀ x, Step x (f x)) :
    periodicPts f ⊆ points := by
  rintro x ⟨n, hn, he⟩
  apply Returns.mem
  refine ⟨n, fun k => f^[k] x, hn, rfl, he, ?_⟩
  intro i _
  change Step (f^[i] x) (f^[i.succ] x)
  rw [iterate_succ_apply']
  exact hf _

theorem periodic_scaled (hd : Discrepancy) {a : ℂ} (ha : IsAlgebraic ℚ a) (hn : a ≠ 0) :
    AlgebraicIndependent Liouvillian (fun i : periodicPts (fun z => a * exp z) => (i : ℂ)) :=
  (joint hd).comp (Set.inclusion (periodic_mem (scaled_step ha hn))) (Set.inclusion_injective _)

theorem periodic_exp (hd : Discrepancy) :
    AlgebraicIndependent Liouvillian (fun i : periodicPts exp => (i : ℂ)) := by
  have h : ∀ x, Step x (exp x) := fun x => ⟨1, isAlgebraic_one, (one_mul _).symm⟩
  exact (joint hd).comp (Set.inclusion (periodic_mem h)) (Set.inclusion_injective _)

theorem outside (hd : Discrepancy) {x : ℂ} (h : Returns x) : Transcendental Liouvillian x :=
  (joint hd).transcendental ⟨x, h.mem⟩

end MathLab.ExpCycle

