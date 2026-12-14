module

public import MathLab.BlockTannery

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
variable {r : ℝ} (hr : r ≤ 1)

def rho := ⨅ n, root hr n
def total (x : ℝ) := ∑' j, term x j

theorem rho_nonneg : 0 ≤ rho hr := le_ciInf fun n => (spec hr n).1.le

theorem bounded : BddBelow (Set.range (root hr)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (spec hr n).1.le

theorem rho_below (n : ℕ) : rho hr < root hr n :=
  (ciInf_le (bounded hr) (n+1)).trans_lt (decreasing hr (Nat.lt_succ_self n))

theorem rho_lt_one : rho hr < 1 := (rho_below hr 0).trans (below hr 0)

theorem convergence : Tendsto (root hr) atTop (𝓝 (rho hr)) :=
  tendsto_atTop_ciInf (decreasing hr).antitone (bounded hr)

theorem fixed : total (rho hr) = 1 + r * rho hr := by
  let f (n : ℕ) := term (root hr n)
  have h (j : ℕ) : Tendsto (fun n => f n j) atTop (𝓝 (term (rho hr) j)) :=
    ((convergence hr).pow (j+1)).rexp.sub_const 1
  have hh (n j : ℕ) : ‖f n j‖ ≤ Real.exp 1 * (root hr 0)^j := by
    rw [Real.norm_of_nonneg (term_nonneg j (spec hr n).1.le)]
    exact term_bound (spec hr n).1.le ((decreasing hr).antitone (Nat.zero_le n))
      (below hr 0).le j
  have hu := sum_limit ((summable_geometric_of_lt_one (spec hr 0).1.le
    (below hr 0)).mul_left _) h hh
  exact tendsto_nhds_unique hu (((convergence hr).const_mul r).const_add 1 |>.congr'
    (Eventually.of_forall fun n => (equation hr n).symm))

theorem rho_pos : 0 < rho hr := by
  refine (rho_nonneg hr).lt_of_ne fun h => ?_
  have he := fixed hr
  rw [← h] at he
  simp [total,term] at he

include hr in
theorem total_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    total x - r * x < total y - r * y := by
  have h := (summable (hx.trans hxy.le) hy).sub (summable hx (hxy.trans hy))
  have he := h.le_tsum 0 (fun j _ => sub_nonneg.mpr (term_mono j hx hxy.le))
  rw [Summable.tsum_sub (summable (hx.trans hxy.le) hy) (summable hx (hxy.trans hy))] at he
  change term y 0 - term x 0 ≤ total y - total x at he
  rw [term_zero,term_zero] at he
  linarith [Row.rise hx hxy,mul_le_of_le_one_left (sub_nonneg.mpr hxy.le) hr]

theorem unique {x : ℝ} (hx : 0 < x) (hu : x < 1) (he : total x = 1 + r*x) :
    x = rho hr := by
  rcases lt_trichotomy x (rho hr) with h|h|h
  · linarith [total_lt hr hx.le h (rho_lt_one hr),fixed hr]
  · exact h
  · linarith [total_lt hr (rho_nonneg hr) h hu,fixed hr]

end Series

end MathLab.Blocks

