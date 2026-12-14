import MathLab.PoleMatch
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Analysis.Normed.Group.Quotient

/-! Undoing a nonzero eigenvalue preserves every closed T-invariant subspace containing the feedback vector. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

open Delay
variable {M : Submodule ℂ H}

theorem steps_in (hs : stable T M) (hx : x ∈ M) (j : ℕ) : (T^j) x ∈ M := by
  induction j with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact hs _ ih

theorem feedback_in (hs : stable T M) (hx : x ∈ M) (φ : H →L[ℂ] ℂ) :
    stable (add T φ x) M := by
  intro u hu
  rw [feedback]
  exact M.add_mem (hs _ hu) (M.smul_mem _ hx)

variable [CompleteSpace H]

theorem resolvent_in (h : Quasi T) (hc : IsClosed (M : Set H)) (hs : stable T M)
    (hx : x ∈ M) (a : ℂ) : U T a x ∈ M := by
  let : IsClosed (M : Set H) := hc
  by_contra hn
  have hn' : M.mkQL (U T a x) ≠ 0 := by
    rwa [Submodule.mkQL_apply,Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero]
  obtain ⟨ψ,_,hψ⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hn')
  let f := ψ.comp M.mkQL
  have he (n : ℕ) : f ((T^n) x) = 0 := by
    rw [show f = ψ.comp M.mkQL from rfl,ContinuousLinearMap.comp_apply,Submodule.mkQL_apply,
      Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero M).mpr (steps_in hs hx n),map_zero]
  have hz : entry T f x a = 0 := by
    rw [← Complex.taylorSeries_eq_of_entire (h.entry_diff f x) 0 a]
    simp only [h.entry_jet,he,mul_zero,smul_zero,tsum_zero]
  change ψ (M.mkQL (U T a x)) = 0 at hz
  exact (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn')) (hψ.symm.trans hz)

theorem Step.in_space {a : ℂ} (s : Step T φ a x y u) (h : Quasi T)
    (hc : IsClosed (M : Set H)) (hs : stable T M) (hx : x ∈ M) : y ∈ M := by
  have hu : u = U T a ((-a) • x) := by
    rw [s.diff,smul_sub,neg_smul,neg_smul,smul_inv_smul₀ s.nz,sub_neg_eq_add,add_comm,
      ← sub_eq_add_neg,← s.next]
    exact (cancel h u).symm
  rw [←s.next,hu]
  exact hs _ (resolvent_in h hc hs (M.smul_mem _ hx) _)

theorem center_in (h : Quasi T) (hin : Function.Injective T) (hy : Quasi (add T φ y))
    (hc : IsClosed (M : Set H)) (hs : stable T M) (hx : x ∈ M)
    (he : atLevel T φ x y k) : y ∈ M := by
  induction k generalizing x with
  | zero =>
    have hz : x = y := sub_eq_zero.mp (by simpa [atLevel] using he)
    rwa [←hz]
  | succ k ih =>
    by_cases hq : Quasi (add T φ x)
    · rwa [←collapse h hin hy hq he]
    rw [center_iff h] at hq
    push Not at hq
    obtain ⟨a,ha⟩ := hq
    obtain ⟨v,u,s⟩ := strip h ha
    exact ih (s.in_space h hc hs hx) (s.down y hy he)

end MathLab.Pole
