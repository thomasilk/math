import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from rational proportions to finite cardinalities. Useful open
conditions can be maintained when choosing rational parameters. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
namespace Two


open Filter Topology

theorem upper_rat {x : ℝ} {P : ℝ → Prop} (hp : ∀ᶠ z in 𝓝 x, P z) :
    ∃ r : ℚ, x < (r:ℝ) ∧ P r := by
  obtain ⟨l,u,⟨hx,hx'⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn hx'
  exact ⟨r,h₁,h ⟨hx.trans h₁,h₂⟩⟩

theorem fraction_size {x : ℚ} (h : 0 ≤ (x:ℝ)) {M : ℕ} (hm : x.den ∣ M) :
    ∃ k : ℕ, (k:ℝ) = (x:ℝ)*M := by
  obtain ⟨n,rfl⟩ := hm
  have h₀ : 0 < (x.den:ℝ) := by exact_mod_cast x.den_pos
  have hx : 0 ≤ x.num := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp h)
  refine ⟨x.num.toNat*n,?_⟩
  have he : (x.num.toNat:ℝ) = (x.num:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
  rw [Nat.cast_mul,Nat.cast_mul,he]
  rw [Rat.cast_def]
  field_simp

theorem many_common {q u : ℚ} (hq : 0 ≤ (q:ℝ)) (hu : 0 ≤ (u:ℝ)) (b : ℝ) :
    ∃ M k l : ℕ, 0 < M ∧ b < M ∧ (k:ℝ) = (q:ℝ)*M ∧ (l:ℝ) = (u:ℝ)*M := by
  obtain ⟨j,hj⟩ := exists_nat_gt b
  let M := q.den*u.den*(j+1)
  have hp := Nat.mul_pos q.den_pos u.den_pos
  have hM : 0 < M := Nat.mul_pos hp (by omega)
  have hi : j+1 ≤ M := Nat.le_mul_of_pos_left _ hp
  obtain ⟨k,hk⟩ := fraction_size hq (M := M)
    (dvd_mul_of_dvd_left (Nat.dvd_mul_right ..) _)
  obtain ⟨l,hl⟩ := fraction_size hu (M := M)
    (dvd_mul_of_dvd_left (Nat.dvd_mul_left ..) _)
  exact ⟨M,k,l,hM,hj.trans_le (by exact_mod_cast (show j ≤ M by omega)),hk,hl⟩

end Two

end MathLab.Fill.Stars
