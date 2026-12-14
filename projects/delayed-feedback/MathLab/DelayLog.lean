import MathLab.DelayHigh
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! At its first possible nonzero degree a normalized exponential has the same Taylor coefficient as its logarithm. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {f h : ℂ → ℂ} {d : ℕ}

theorem log_jet (hf : Differentiable ℂ f) (h0 : f 0 = 1) (hh : Differentiable ℂ h)
    (he : ∀ z, f z = exp (h z)) (n : ℕ)
    (hz : ∀ k : ℕ, 0 < k → k ≤ n → iteratedDeriv k f 0 = 0) :
    iteratedDeriv (n+1) h 0 = iteratedDeriv (n+1) f 0 := by
  have hd : deriv f = f * deriv h := by
    funext z
    have hu : HasDerivAt f (exp (h z) * deriv h z) z :=
      ((hh z).hasDerivAt.cexp).congr_of_eventuallyEq
        (Eventually.of_forall he)
    rw [hu.deriv, Pi.mul_apply, he]
  rw [iteratedDeriv_succ', iteratedDeriv_succ' (f:=f), hd,
    iteratedDeriv_mul hf.contDiff.contDiffAt hh.deriv.contDiff.contDiffAt, Finset.sum_eq_single 0]
  · simp [h0]
  · intro j hj hj0
    rw [hz j (Nat.pos_of_ne_zero hj0) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), mul_zero, zero_mul]
  · simp

theorem Disks.only (hs : Disks d f) (hf : Differentiable ℂ f)
    (hn : ∀ z, f z ≠ 0) (h0 : f 0 = 1) (hd : 0 < d)
    (hz : ∀ k : ℕ, 0 < k → k < d → iteratedDeriv k f 0 = 0)
    {a : ℂ} (ha : iteratedDeriv d f 0 = d.factorial * a) :
    ∀ z, f z = exp (a*z^d) := by
  obtain ⟨h,hh,hh0,he⟩ := entire_log hf hn
  simp only [h0, one_mul] at he
  have hl (k : ℕ) (hk : 0 < k) (hle : k ≤ d) :
      iteratedDeriv k h 0 = iteratedDeriv k f 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact log_jet hf h0 hh he k (fun i hi hi' => hz i hi (by omega))
  have hk (k : ℕ) (hne : k ≠ d) : iteratedDeriv k h 0 = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases hk0 : k = 0
      · simp [hk0, hh0]
      · rw [hl k (Nat.pos_of_ne_zero hk0) hlt.le, hz k (Nat.pos_of_ne_zero hk0) hlt]
    · exact hs.high hh hh0 he k hgt
  intro z
  rw [he z]
  congr 1
  conv_lhs => rw [← Complex.taylorSeries_eq_of_entire hh 0 z, tsum_eq_single d
    (fun k hne => by simp [hk k hne])]
  rw [hl _ hd le_rfl, ha, sub_zero, smul_eq_mul, smul_eq_mul]
  have hfac : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  field_simp

end MathLab.Delay
