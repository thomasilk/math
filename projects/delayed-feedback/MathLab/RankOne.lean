import MathLab.SmallPowers
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
For certain quasinilpotent operators without invariant subspaces, every
rank-one perturbation has infinitely many nonzero eigenvalues.

See A. Tcaciuc, arXiv:1805.03277, §2 and Question 1.
See also Bračič, Drnovšek, Kandić, Müller and Peperko, arXiv:2612.04103,
§6 for the classical alternatives and a different sufficient growth condition.
Here only sparse power estimates are required.
-/
noncomputable section
namespace MathLab
open Module Set

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T F : H →L[ℂ] H} {x : H} {φ : H →L[ℂ] ℂ}

/-- The algebraic rank condition suffices. The resulting functional is continuous. -/
theorem rank_one_representation (hr : Module.rank ℂ (LinearMap.range F.toLinearMap) = 1) :
    ∃ (x : H) (φ : H →L[ℂ] ℂ), x ≠ 0 ∧ φ ≠ 0 ∧ F = φ.smulRight x := by
  obtain ⟨v, hv, he⟩ := finrank_eq_one_iff'.mp (rank_eq_one_iff_finrank_eq_one.mp hr)
  let x : H := v.val
  have hx : x ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨ψ, _, hψ⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx)
  change ψ x = (↑‖x‖ : ℂ) at hψ
  let φ : H →L[ℂ] ℂ := (↑‖x‖ : ℂ)⁻¹ • (ψ.comp F)
  have ht : (↑‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  have ha (w : H) (c : ℂ) (h : c • x = F w) : φ w = c := by
    change (↑‖x‖ : ℂ)⁻¹ * ψ (F w) = c
    rw [← h, map_smul, hψ, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ ht, mul_one]
  refine ⟨x, φ, hx, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := v.property
    have hu : φ w = 1 := ha w 1 (by rw [one_smul]; exact hw.symm)
    intro hf
    simp [hf] at hu
  · ext w
    obtain ⟨c, hc⟩ := he (⟨F w, w, rfl⟩ : LinearMap.range F.toLinearMap)
    have h : c • x = F w := congrArg Subtype.val hc
    rw [ContinuousLinearMap.smulRight_apply, ha w c h]
    exact h.symm

variable [CompleteSpace H]

/-- At each solution of response(z)=1, the vector U(z)x is an eigenvector. -/
theorem Quasi.eigenvalue (h : Quasi T) {z : ℂ} (e : response T φ x z = 1) :
    z⁻¹ ≠ 0 ∧ End.HasEigenvalue (T + φ.smulRight x).toLinearMap z⁻¹ := by
  let y := U T z x
  change z * φ y = 1 at e
  have hz : z ≠ 0 := by intro hh; simp [hh] at e
  have hy : y ≠ 0 := by intro hh; simp [hh] at e
  have hu : y - z • T y = x := by
    have hh := congrArg (fun S : H →L[ℂ] H => S x) (h.U_left z)
    simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, smul_apply, y] using hh
  refine ⟨inv_ne_zero hz, End.hasEigenvalue_of_hasEigenvector
    (x := y) ⟨End.mem_eigenspace_iff.mpr ?_, hy⟩⟩
  change T y + φ y • x = z⁻¹ • y
  calc
    _ = z⁻¹ • (z • (T y + φ y • x)) := (inv_smul_smul₀ hz _).symm
    _ = _ := by rw [smul_add, smul_smul, e, one_smul, ← hu, add_sub_cancel]

/-- A nonzero eigenvalue excludes quasinilpotence. -/
theorem Quasi.no_nonzero_eigenvalue (h : Quasi T) {c : ℂ} (hc : c ≠ 0)
    (he : End.HasEigenvalue T.toLinearMap c) : False := by
  obtain ⟨y, hy, hn⟩ := he.exists_hasEigenvector
  have hu : T y = c • y := End.mem_eigenspace_iff.mp hy
  have hd : (1 - c⁻¹ • T) y = 0 := by
    rw [sub_apply, one_apply_eq_self, smul_apply, hu, inv_smul_smul₀ hc, sub_self]
  have hw := congrArg (fun S : H →L[ℂ] H => S y) (h.U_right c⁻¹)
  simp only [mul_apply_eq_comp, hd, map_zero, one_apply_eq_self] at hw
  exact hn hw.symm

theorem Quasi.rank_one (h : Quasi T) (ht : ‖T‖ ≤ 1) {q : ℕ → ℕ}
    (hq : StrictMono q) (hb : ∀ n, ‖T ^ (q n)‖ ≤ tiny (q n))
    (hm : NoMiddle T) (hi : ¬FiniteDimensional ℂ H)
    (hr : Module.rank ℂ (LinearMap.range F.toLinearMap) = 1) :
    {c : ℂ | c ≠ 0 ∧ End.HasEigenvalue (T + F).toLinearMap c}.Infinite ∧ ¬Quasi (T + F) := by
  obtain ⟨x, φ, hx, hφ, rfl⟩ := rank_one_representation hr
  have ha := h.all_values ht hq hb hm hi hx hφ 1
  have hb' : {c : ℂ | c ≠ 0 ∧ End.HasEigenvalue (T + φ.smulRight x).toLinearMap c}.Infinite := by
    apply (ha.image (f := Inv.inv) inv_injective.injOn).mono
    rintro _ ⟨z, hz, rfl⟩
    exact h.eigenvalue hz
  refine ⟨hb', fun h' => ?_⟩
  obtain ⟨c, hc, he⟩ := hb'.nonempty
  exact h'.no_nonzero_eigenvalue hc he

end MathLab
