import MathLab.PoleObservable
import MathLab.PoleCostBound
import MathLab.PoleFront

/-! The centered feedback has a pure exponential determinant. Its first k levels can carry an arbitrary list of length k. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000

theorem gauge_response (d k : ℕ) (z : ℂ) :
    response (forward d k) (gauge d k) (point k) z = 1 - exp (-(1:ℂ)*z^(d+1)) := by
  rw [← exact_response d z,response,response]
  congr 1
  have ht := forward_quasi d k
  have ha := device_quasi d
  rw [← Complex.taylorSeries_eq_of_entire (ht.entry_diff _ _) 0 z,
    ← Complex.taylorSeries_eq_of_entire (ha.entry_diff _ _) 0 z]
  simp only [ht.entry_jet,ha.entry_jet,gauge_moments]

theorem gauge_center (d k : ℕ) : Quasi (add (forward d k) (gauge d k) (point k)) :=
  (power_exp (forward_quasi d k) (gauge_response d k)).1

theorem gauge_first (d k : ℕ) :
    gauge d k ((forward d k^d) (point k)) = 1 := by rw [gauge_moments,measured_first]

theorem gauge_early (d k : ℕ) (j : ℕ) (hj : j < d) :
    gauge d k ((forward d k^j) (point k)) = 0 := by
  rw [gauge_moments,measured_earlier d j hj]

theorem cost_exact (d k : ℕ) :
    lowerRate (forward d k^(d+1)) = ENNReal.ofReal (Real.exp 1) := by
  have ht := (normal (cost_finite d k) (gauge_early d k) (gauge_center d k)).2
  rw [gauge_first,norm_one,mul_one] at ht
  apply le_antisymm (upper_cost d k)
  exact (ENNReal.ofReal_le_ofReal ht).trans_eq (ENNReal.ofReal_toReal (cost_finite d k))

theorem gauge_choices (d k : ℕ) {L : Multiset ℂ} (hL : (0:ℂ) ∉ L) (hl : L.card ≤ k) :
    ∃! v, over (forward d k) (gauge d k) v (point k) ∧
      realizes (add (forward d k) (gauge d k) v) L :=
  (at_center (forward_quasi d k) (forward_inj d k) (gauge_center d k) hL).mpr
    (room_short (front_room d k) hl)

end MathLab.Pole
