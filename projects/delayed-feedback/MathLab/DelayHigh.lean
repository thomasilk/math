import MathLab.ThinEntire
import Mathlib.Analysis.Complex.TaylorSeries

/-! A logarithm with subcritical real part on arbitrarily large disks has no Taylor coefficients of degree above d. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

/-- Only selected disks are required. The radius can depend on ε. -/
def Disks (d : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, ∃ R > A,
    ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ Real.exp (ε * R^(d+1))

variable {f h : ℂ → ℂ} {d : ℕ}

theorem Disks.high (hf : Disks d f) (hh : Differentiable ℂ h) (h0 : h 0 = 0)
    (he : ∀ z, f z = exp (h z)) (k : ℕ) (hk : d < k) : iteratedDeriv k h 0 = 0 := by
  by_contra hn
  let a := ‖iteratedDeriv k h 0‖
  let b := (k.factorial : ℝ) * 2 * 2^k
  have ha : 0 < a := norm_pos_iff.mpr hn
  have hb : 0 < b := by unfold b; positivity
  let ε := a/(2*b)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨R,hR,HR⟩ := hf ε hε 1
  have hr : 0 < R := by linarith
  have hre : MapsTo h (ball 0 R) {w | w.re ≤ ε*R^(d+1)} := by
    intro w hw
    have hu := HR w (mem_ball_zero_iff.mp hw)
    rw [he w, norm_exp] at hu
    exact Real.exp_le_exp.mp hu
  have bound : ∀ w ∈ sphere (0:ℂ) (R/2), ‖h w‖ ≤ 2*(ε*R^(d+1)) := by
    intro w hw
    have ht : ‖w‖ = R/2 := by simpa using mem_sphere_iff_norm.mp hw
    have hu : ‖w‖ < R := by linarith
    have hc := Complex.borelCaratheodory_zero (by positivity) hh.differentiableOn hre hr
      (mem_ball_zero_iff.mpr hu) h0
    exact hc.trans ((div_le_iff₀ (sub_pos.mpr hu)).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by positivity) hh.diffContOnCl bound
  have hs : a ≤ b*ε := by
    calc
      _ ≤ _ := ht
      _ ≤ (k.factorial:ℝ) * (2 * (ε * R^k)) / (R/2)^k := by
        gcongr
        exact hR.le
        exact hk
      _ = b*ε := by unfold b; rw [div_pow]; field_simp
  have hu : b*ε = a/2 := by unfold ε; field_simp
  linarith

end MathLab.Delay
