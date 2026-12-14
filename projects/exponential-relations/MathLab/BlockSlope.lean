module

public import MathLab.BlockLimit

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Series
open Filter Topology

def differential (x : ℝ) (j : ℕ) :=
  Real.exp (x^(j+1)) * ((↑j+1) * x^j)

def bound (x : ℝ) (j : ℕ) := Real.exp 1 * ((↑j+1) * x^j)
def derivative (x : ℝ) := ∑' j, differential x j

theorem diff (x : ℝ) (j : ℕ) :
    HasDerivAt (fun t => term t j) (differential x j) x := by
  have hd := (((hasDerivAt_id' x).pow (j+1)).exp).sub_const 1
  simpa [term,differential] using hd

variable {x b : ℝ}

theorem summable_bound (hx : 0 ≤ x) (hu : x < 1) : Summable (bound x) := by
  have hh := summable_pow_mul_geometric_of_norm_lt_one 1 (r := x) (by
    rw [Real.norm_of_nonneg hx];exact hu)
  unfold bound
  simpa only [add_mul,one_mul,pow_one] using
    (hh.add (summable_geometric_of_lt_one hx hu)).mul_left (Real.exp 1)

theorem diff_nonneg (hx : 0 ≤ x) (j : ℕ) : 0 ≤ differential x j := by
  unfold differential
  positivity

theorem diff_bound (hx : 0 ≤ x) (h : x ≤ b) (hb : b ≤ 1) (j : ℕ) :
    differential x j ≤ bound b j := by
  have hh := pow_le_one₀ hx (h.trans hb) (n := j+1)
  unfold differential bound
  have := hx.trans h
  gcongr

theorem summable_diff (hx : 0 ≤ x) (hu : x < 1) : Summable (differential x) :=
  Summable.of_nonneg_of_le (diff_nonneg hx) (diff_bound hx le_rfl hu.le) (summable_bound hx hu)

theorem lower (hx : 0 < x) (hu : x < 1) : 1 < derivative x := by
  have he := (summable_diff hx.le hu).le_tsum 0 (fun j _ => diff_nonneg hx.le j)
  have hh : 1 < differential x 0 := by simpa [differential] using Real.exp_lt_exp.mpr hx
  exact hh.trans_le he

theorem secant_bound {y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (h : y ≤ b) (hb : b ≤ 1) (j : ℕ) :
    ‖(term y j - term x j) / (y - x)‖ ≤ bound b j := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun t => term t j) (fun t => differential t j)
    hxy (by unfold term;fun_prop) (fun t _ => diff t j)
  have h0 := hx.trans hc.1.le
  rw [← he,Real.norm_of_nonneg (diff_nonneg h0 j)]
  exact diff_bound h0 (hc.2.le.trans h) hb j

variable {r : ℝ} (hr : r ≤ 1)

def secants (n : ℕ) :=
  ∑ j ∈ Finset.range (n+2), (term (root hr n) j - term (rho hr) j) / (root hr n - rho hr)

theorem secant_limit : Tendsto (secants hr) atTop (𝓝 (derivative (rho hr))) := by
  have h0 : Tendsto (root hr) atTop (𝓝[≠] (rho hr)) :=
    tendsto_nhdsWithin_iff.mpr ⟨convergence hr,Eventually.of_forall
      fun n => (rho_below hr n).ne'⟩
  let f (n j : ℕ) := (term (root hr n) j - term (rho hr) j) / (root hr n - rho hr)
  have h1 (j : ℕ) : Tendsto (fun n => f n j) atTop (𝓝 (differential (rho hr) j)) := by
    simpa only [Function.comp_def,slope_def_field,f] using
      (hasDerivAt_iff_tendsto_slope.mp (diff (rho hr) j)).comp h0
  exact sum_limit (summable_bound (spec hr 0).1.le (below hr 0)) h1
    (fun n j => secant_bound (rho_nonneg hr) (rho_below hr n)
      ((decreasing hr).antitone (Nat.zero_le n)) (below hr 0).le j)

end Series

end MathLab.Blocks

