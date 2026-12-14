import MathLab.DelayGroup
import MathLab.DelayRotate

/-! All but the last residue class vanish when the response is a function of z^(d+1). The surviving class is the resolvent of T^(d+1). -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

theorem early_zero (h : Quasi T) {f : ℂ → ℂ}
    (hs : ∀ z, response T φ x z = f (z^(d+1)))
    {j : ℕ} (hj : j < d) (k : ℕ) :
    φ (((T^(d+1))^k) ((T^j) x)) = 0 := by
  rw [← mul_apply_eq_comp, ← pow_mul, ← pow_add]
  apply sparse (Nat.succ_pos d) h hs
  rw [add_assoc]
  intro hv
  have ht : d+1 ∣ j+1 := (Nat.dvd_add_right (dvd_mul_right (d+1) k)).mp hv
  have hl := Nat.le_of_dvd (Nat.succ_pos j) ht
  omega

theorem reduce (h : Quasi T) (hp : Quasi (T^(d+1))) {f : ℂ → ℂ}
    (hs : ∀ z, response T φ x z = f (z^(d+1))) :
    ∀ w, response (T^(d+1)) φ ((T^d) x) w = f w := by
  intro w
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (Nat.succ_pos d)
  rw [← hs, response, response, group_entry h hp, Finset.sum_eq_single d]
  · rw [pow_succ', mul_assoc]
  · intro j hj hn
    have hu := Finset.mem_range.mp hj
    have ht := silent hp (early_zero h hs (show j < d by omega))
    rw [ht, mul_zero]
  · simp

end MathLab.Delay
