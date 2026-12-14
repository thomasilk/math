import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Two pulses can reach a prescribed position exactly when the timing constraint holds modulo the greatest common divisor. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

theorem timings {r m k j : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hd : r.gcd m ∣ k+j+1) :
    ∃ a b : ℕ, r ∣ k+a+1 ∧ m ∣ a+b+1 ∧ r ∣ b+j+1 := by
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder' (n:=r) (m:=m) hd.modEq_zero_nat.symm
  let A := r*(k+1)
  let B := z + (r*m)*(A+j+1)
  have ha : k+1 ≤ A := Nat.le_mul_of_pos_left _ hr
  have hb : A+j+1 ≤ B := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hr hm)).trans
    (Nat.le_add_left _ _)
  have hA : r ∣ A := Nat.dvd_mul_right _ _
  have hB : r ∣ B := dvd_add (Nat.modEq_zero_iff_dvd.mp hz)
    (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _)
  have hu : B ≡ k+j+1 [MOD m] := by
    have hc : m ∣ (r*m)*(A+j+1) := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
    simpa [B] using hz'.add hc.modEq_zero_nat
  refine ⟨A-(k+1), B-(A+j+1), ?_, ?_, ?_⟩
  · convert hA using 1
    omega
  · have hh := (Nat.modEq_iff_dvd' (show k+j+1 ≤ B by omega)).mp hu.symm
    convert hh using 1
    omega
  · convert Nat.dvd_sub hB hA using 1
    omega

end MathLab.Delay
