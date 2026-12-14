module

public import MathLab.ProfileProduce

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

variable {q : ℚ}

/-- A rational power of an exponential is algebraic over that exponential. -/
theorem rat_power (i : ℕ) (q : ℚ) (h : exp x ∈ stair i) :
    exp ((q:ℂ)*x) ∈ stair i := by
  apply stair_full i
  apply IsAlgebraic.of_pow q.den_pos
  have he : (q.den:ℂ)*(q:ℂ) = q.num := by exact_mod_cast q.den_mul_eq_num
  rw [← exp_nat_mul,← mul_assoc,he,exp_int_mul]
  exact member_alg ((stair i).toSubfield.zpow_mem h q.num)

theorem At.exp_scale (h : At (exp x) i) (hq : q ≠ 0) :
    At (exp ((q:ℂ)*x)) i := by
  apply h.eqv
  intro k
  refine ⟨rat_power k q,fun he => ?_⟩
  have e := rat_power k q⁻¹ he
  rwa [Rat.cast_inv,inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hq)] at e

theorem At.rat_scale (h : At x i) (hq : q ≠ 0) : At ((q:ℂ)*x) i := by
  rw [mul_comm]
  exact h.mul_low (rationals _ _) (Rat.cast_ne_zero.mpr hq)

theorem hit {u : ℝ} (hs : seed ≤ s) (ht : seed ≤ t) (hu : t < u) :
    ∃ q : ℚ, q ≠ 0 ∧ t < (q:ℝ)*s ∧ (q:ℝ)*s < u := by
  have hp := seed_spec.1.trans_le hs
  obtain ⟨q,hl,hh⟩ := exists_rat_btwn (div_lt_div_of_pos_right hu hp)
  have hq : 0 < q := Rat.cast_pos.mp ((div_pos (seed_spec.1.trans_le ht) hp).trans hl)
  exact ⟨q,hq.ne',(div_lt_iff₀ hp).mp hl,(lt_div_iff₀ hp).mp hh⟩

theorem Pair.dense {u : ℝ} (h : Pair i j s) (ht : seed ≤ t) (hu : t < u) :
    ∃ v : ℝ, t < v ∧ v < u ∧ At (v:ℂ) (2*i) ∧ At (exp (v:ℂ)) (2*j+1) := by
  obtain ⟨q,hq,hl,hh⟩ := hit h.1 ht hu
  refine ⟨q*s,hl,hh,?_⟩
  rw [ofReal_mul,ofReal_ratCast]
  exact ⟨h.2.2.1.rat_scale hq,h.2.2.2.exp_scale hq⟩

end MathLab.ElPaths.Levels

