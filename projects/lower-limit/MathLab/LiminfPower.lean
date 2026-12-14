import MathLab.Resolvent
import Mathlib.Topology.Order.LiminfLimsup

/-!
The lower limit is taken in the extended nonnegative reals.
This avoids any boundedness assumption on the upper limit.
-/
noncomputable section
namespace MathLab
open Topology Set Filter
variable {A : Type*} [NormedRing A] {T : A}

def rate (T : A) (q : ℕ) : ℝ := q * (‖T ^ q‖ ^ (1 / (q : ℝ)))

theorem rate_nonneg (T : A) (q : ℕ) : 0 ≤ rate T q :=
  mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

def lowerRate (T : A) : ENNReal :=
  liminf (fun q : ℕ => ENNReal.ofReal (rate T q)) atTop

theorem lowerRate.subsequence (h : lowerRate T = 0) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧ Tendsto (rate T ∘ q) atTop (𝓝 0) := by
  obtain ⟨q, hq, hu⟩ := exists_seq_tendsto_liminf (f := atTop)
    (u := fun q : ℕ => ENNReal.ofReal (rate T q))
  change Tendsto _ _ (𝓝 (lowerRate T)) at hq
  rw [h] at hq
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hq
  refine ⟨q, hu, ?_⟩
  simpa only [Function.comp_def, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (rate_nonneg T _)] using he

/-- At scale B, the q-th term of the geometric sum on the disk of radius Bq
is small, for some arbitrarily large q. -/
theorem lowerRate.small (h : lowerRate T = 0) (B : ℝ) (hB : 0 < B) (N : ℕ) :
    ∃ q : ℕ, N < q ∧ (B*q)^q * ‖T^q‖ ≤ 1/2 := by
  obtain ⟨f, hf, he⟩ := lowerRate.subsequence h
  have hl : Tendsto (fun n => B * rate T (f n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using he.const_mul B
  obtain ⟨n, hn, hu⟩ := ((hf.eventually (eventually_gt_atTop N)).and
    (hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  let q := f n
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hn
  refine ⟨q, hn, ?_⟩
  have hb : (B * rate T q)^q ≤ (1/2 : ℝ)^q :=
    pow_le_pow_left₀ (mul_nonneg hB.le (rate_nonneg T _)) (le_of_lt hu) _
  unfold rate at hb
  rw [← mul_assoc, mul_pow, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) hq.ne'] at hb
  exact hb.trans (pow_le_of_le_one (by norm_num) (by norm_num) hq.ne')

variable [NormedAlgebra ℂ A] [CompleteSpace A]

theorem lowerRate.quasi (h : lowerRate T = 0) : Quasi T := by
  obtain ⟨q, hq, hq'⟩ := lowerRate.subsequence h
  have hc : Tendsto (fun n : ℕ => ‖T ^ (q n)‖ ^ (1 / (q n : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hq' (Eventually.of_forall (fun n => ?_)) ?_
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · filter_upwards [hq.eventually (eventually_ge_atTop 1)] with n hn
      exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _) (by exact_mod_cast hn)
  have hf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  have he : spectralRadius ℂ T = 0 := by
    simpa using tendsto_nhds_unique (hf.comp hq) (ENNReal.tendsto_ofReal hc)
  rw [he] at hf
  have hl := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf
  unfold Quasi
  simpa only [Function.comp_def, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hl

end MathLab
