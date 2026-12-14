import MathLab.WindowEnergy

/-!
Sharp stability and rigidity for the rank/trace window.
The first estimate applies to signed profiles. A mass constraint on the
two halves improves its coefficient. A single observed cumulative mass
at any internal cut also gives a quantitative loss.
-/
noncomputable section
namespace MathLab.Window
open MeasureTheory Set intervalIntegral Real

variable {f : ℝ → ℝ} {w k c : ℝ}

/-- Squared L² distance from the cosine having the same integral as f. -/
def deviation (k : ℝ) (f : ℝ → ℝ) := ∫ x in lo..hi, errorRate k f x ^ 2

theorem deviation_nonneg (k : ℝ) (f : ℝ → ℝ) : 0 ≤ deviation k f :=
  intervalIntegral.integral_nonneg lo_lt_hi.le fun _ _ => sq_nonneg _

theorem deviation_pos (k : ℝ) (hf : Continuous f) {x : ℝ} (hx : x ∈ Icc lo hi)
    (hne : f x ≠ profile k (mass f) x) : 0 < deviation k f := by
  apply intervalIntegral.integral_pos lo_lt_hi
    ((error_cont hf k).pow 2).continuousOn (fun _ _ => sq_nonneg _)
  exact ⟨x, hx, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩

theorem cost_stable (hf : Continuous f) (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π) :
    minimumCost w k * (mass f)^2 + (1 - k^2/π^2) * deviation k f ≤ cost w f := by
  have h := sin_hi hk hπ
  have hl := action_bound k lo_lt_hi (error_lo h f) (error_hi h f) (error_has hf k)
    (error_cont hf k)
  rw [unit_length, gapFactor, div_one] at hl
  rw [cost_exact hf hkw h]
  exact add_le_add_right hl _

theorem cost_lower (hf : Continuous f) (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π) :
    minimumCost w k * (mass f)^2 ≤ cost w f := by
  have hp := gapFactor_pos zero_lt_one hk.le (show k * 1 < π by simpa)
  rw [gapFactor, div_one] at hp
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hp.le (deviation_nonneg k f)))
    (cost_stable hf hkw hk hπ)

theorem cost_strict (hf : Continuous f) (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π)
    {x : ℝ} (hx : x ∈ Icc lo hi) (hne : f x ≠ profile k (mass f) x) :
    minimumCost w k * (mass f)^2 < cost w f := by
  have hp := gapFactor_pos zero_lt_one hk.le (show k * 1 < π by simpa)
  rw [gapFactor, div_one] at hp
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hp (deviation_pos k hf hx hne)))
    (cost_stable hf hkw hk hπ)

/-- Any equality case agrees on the entire interval with the mass-scaled
cosine. Values outside the interval are immaterial. -/
theorem rigidity (hf : Continuous f) (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π)
    (he : cost w f = minimumCost w k * (mass f)^2) :
    EqOn f (profile k (mass f)) (Icc lo hi) := by
  intro x hx
  by_contra hn
  exact (cost_strict hf hkw hk hπ hx hn).ne he.symm

theorem cost_balanced (hf : Continuous f) (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π)
    (hmid : prim f lo 0 = mass f / 2) :
    minimumCost w k * (mass f)^2 + (1 - k^2/(4*π^2)) * deviation k f ≤ cost w f := by
  have h := sin_hi hk hπ
  have hm : errorPath k f ((lo+hi)/2) = 0 := by
    rw [show (lo+hi)/2 = 0 by norm_num [lo, hi]]
    simp [errorPath, centered, hmid, ideal]
  have hl := center_bound k lo_lt_hi (error_lo h f) (error_hi h f) hm
    (error_has hf k) (error_cont hf k)
  rw [unit_length, gapFactor, show (π/(1/2))^2 = 4*π^2 by ring] at hl
  rw [cost_exact hf hkw h]
  exact add_le_add_right hl _

/-- Cost of observing the wrong cumulative mass at any fixed cut. -/
theorem cost_cut (hf : Continuous f) (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π)
    (hc : lo < c) (hc' : c < hi) :
    minimumCost w k * (mass f)^2 +
      (bend k (c-lo) + bend k (hi-c)) * (centered f c - ideal k (mass f) c)^2 ≤
        cost w f := by
  have h := sin_hi hk hπ
  have hlen : k * (hi-lo) < π := by rw [unit_length, mul_one]; exact hπ
  have hs : k * (c-lo) < π :=
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hc' lo) hk).trans hlen
  have ht : k * (hi-c) < π :=
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hc hi) hk).trans hlen
  rw [cost_exact hf hkw h]
  exact add_le_add_right (point_bound hc hc' hk hs ht (error_lo h f) (error_hi h f)
    (error_has hf k) (error_cont hf k)) _

theorem cost_imbalance (hf : Continuous f) (hkw : k^2 = 2*w^2) (hk : 0 < k) (hπ : k < π) :
    minimumCost w k * (mass f)^2 + 2 * bend k hi * (prim f lo 0 - mass f / 2)^2
      ≤ cost w f := by
  have hc := cost_cut hf hkw hk hπ (show lo < 0 by norm_num [lo]) (by norm_num [hi])
  rw [show 0 - lo = hi by norm_num [lo, hi], sub_zero, ← two_mul,
    show ideal k (mass f) 0 = 0 by simp [ideal]] at hc
  rw [sub_zero] at hc
  exact hc

end MathLab.Window

