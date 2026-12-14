import MathLab.DiskBounds
import MathLab.RankOne

/-!
A lower-limit strengthening of the scalar conclusion of
Bračič, Drnovšek, Kandić, Müller and Peperko, arXiv:2612.04103v2,
Theorem 6.3(ii). The upper limit is unrestricted.
-/
noncomputable section
namespace MathLab
open Topology Set Filter Polynomial Module
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T F : H →L[ℂ] H}

theorem lowerRate.sparse (h : lowerRate T = 0)
    (φ : H →L[ℂ] ℂ) (x : H) (c : ℂ) :
    SparseJets (fun z => response T φ x z - c) := by
  intro B hB A hA d
  let L : ℝ := A * B * ‖φ‖ * ‖x‖ * max 1 ‖T‖ ^ d
  let K := max 1 L
  have hk1 : 1 ≤ K := le_max_left _ _
  have hk0 : 0 < K := zero_lt_one.trans_le hk1
  have ho := overhead_pos d
  obtain ⟨q, hq, hb⟩ := lowerRate.small h (K * B * overhead d) (by positivity) d
  have hqp : 1 ≤ q := by omega
  have hL : L ≤ K^q := (le_max_right 1 L).trans (le_self_pow₀ hk1 (by omega))
  refine ⟨q+1, fun k hk => ?_⟩
  have hu := (lowerRate.quasi h).bound_jet φ x c hq hk
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ A * B^(q+1))).trans_lt
  calc
    _ = L * ((B * overhead d * q)^q * ‖T^q‖) := by
      unfold L
      simp only [pow_succ, mul_pow]
      ring
    _ ≤ K^q * ((B * overhead d * q)^q * ‖T^q‖) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = (K * B * overhead d * q)^q * ‖T^q‖ := by rw [← mul_assoc, ← mul_pow]; ring
    _ < 1 := hb.trans_lt (by norm_num)

/-- A finite fiber forces the whole response to be a polynomial. -/
theorem lowerRate.finite_fiber (h : lowerRate T = 0)
    (φ : H →L[ℂ] ℂ) (x : H) (c : ℂ) (hfin : {z | response T φ x z = c}.Finite) :
    ∃ P : ℂ[X], ∀ z, response T φ x z = P.eval z := by
  have hf := (lowerRate.quasi h).response_diff φ x
  have hd := hf.sub (differentiable_const c)
  obtain ⟨P, hP⟩ := (lowerRate.thin h φ x c).polynomial hd
    (lowerRate.sparse h φ x c) (by simpa only [sub_eq_zero] using hfin)
  exact ⟨P + C c, fun z => by rw [eval_add, eval_C, ← hP z, sub_add_cancel]⟩

/-- Either a polynomial or every complex value infinitely often. -/
theorem lowerRate.dichotomy (h : lowerRate T = 0) (φ : H →L[ℂ] ℂ) (x : H) :
    (∃ P : ℂ[X], ∀ z, response T φ x z = P.eval z) ∨
    (∀ c : ℂ, {z | response T φ x z = c}.Infinite) := by
  by_cases hp : ∃ P : ℂ[X], ∀ z, response T φ x z = P.eval z
  · exact Or.inl hp
  · exact Or.inr fun c hfin => hp (lowerRate.finite_fiber h _ _ c hfin)

/-- With no middle subspace the polynomial branch is impossible. -/
theorem lowerRate.rank_one (h : lowerRate T = 0) (hm : NoMiddle T)
    (hi : ¬FiniteDimensional ℂ H) (hr : Module.rank ℂ (LinearMap.range F.toLinearMap) = 1) :
    {c : ℂ | c ≠ 0 ∧ End.HasEigenvalue (T + F).toLinearMap c}.Infinite ∧ ¬Quasi (T + F) := by
  obtain ⟨x, φ, hx, hφ, rfl⟩ := rank_one_representation hr
  have hT := lowerRate.quasi h
  rcases lowerRate.dichotomy h φ x with ⟨P, hP⟩ | ha
  · exact False.elim (hT.response_not_polynomial hm hi hx hφ P hP)
  have he : {c : ℂ | c ≠ 0 ∧ End.HasEigenvalue (T + φ.smulRight x).toLinearMap c}.Infinite := by
    apply ((ha 1).image (f := Inv.inv) inv_injective.injOn).mono
    rintro _ ⟨z, hz, rfl⟩
    exact hT.eigenvalue hz
  refine ⟨he, fun h' => ?_⟩
  obtain ⟨c, hc, he'⟩ := he.nonempty
  exact h'.no_nonzero_eigenvalue hc he'

#print axioms lowerRate.dichotomy
#print axioms lowerRate.rank_one

end MathLab
