import Questions
import MathLab.FrameRateEquation
import MathLab.FrameCellMinimum

namespace Proof
open MathLab.Fill MathLab.Fill.Stars.Two Module

theorem equation : Questions.Equation :=
  fun _ _ _ hc hle _ hm => rate_equation hc hle hm

theorem by_count : Questions.FixedCount := by
  intro a c m hc hle _ hm t G S E _ _ _ _ _ _ _ _ ρ P B R hρ hP hcomm hD hn hR hl hu
  exact enough_copies hρ hP hcomm hc hle hm R hD hn hR hl hu t

theorem count_sharp : Questions.FixedSharp :=
  fun _ _ _ hc hle ha hm _ _ _ hp hpa hw => count_obstruction hc hle ha hm hp hpa hw

theorem any_budget : Questions.EveryBudget := by
  intro a c m hc hle _ hm L w hL hw G S E _ _ _ _ _ _ _ _ ρ P B R hρ hP hcomm hD hn hR hl hu
  exact enough_at_any_budget hρ hP hcomm hc hle hm R hD hn hR hl hu hL hw

theorem any_sharp : Questions.EverySharp :=
  fun _ _ _ hc hle ha hm _ _ hL hw => not_payable hc hle ha hm hL hw

theorem long_budget : Questions.ContinuousBound := by
  intro a c m hc hle _ hm L r h₁ h₂ G S E _ _ _ _ _ _ _ _ ρ P B R hρ hP hcomm hD hn hR hl hu
  obtain ⟨J,hJ,hcov⟩ := enough_budget hρ hP hcomm hc hle hm R hD hn hR hl hu h₁ h₂
  rw [mul_right_comm _ (finrank ℂ (LinearMap.range P) : ℝ)] at hcov
  exact ⟨J,hJ,hcov⟩

theorem price_sharp : Questions.ContinuousSharp :=
  fun _ _ _ hc hle ha hm _ _ hL hw => budget_obstruction hc hle ha hm hL hw

theorem cutoff : Questions.Threshold :=
  fun _ _ _ hc hle ha hm _ hL => exact_threshold hc hle ha hm hL

theorem original_bounds : Questions.Unrounded := by
  intro b L hb hL G S E _ _ _ _ _ _ _ _ ρ P B R hρ hP hcomm hD hn hR hl hu
  have he : Questions.aB b - Questions.cB b = (b^8)⁻¹ := by
    rw [Questions.cB,sub_sub_cancel,inv_pow,← pow_mul]
  rw [he] at hR
  rw [Questions.aB,sub_sub_cancel,← div_eq_mul_inv] at hl
  rw [Questions.mB,← div_eq_mul_inv] at hu
  exact raw_exact hρ hP hcomm hb R hD hn hR hl hu hL

theorem original_sharp : Questions.UnroundedSharp :=
  fun _ _ _ hb hL hw => gap_failure hb hL hw

theorem simple : Questions.Simple := by
  intro b L hb hL G S E _ _ _ _ _ _ _ _ ρ P B R hρ hP hcomm hD hn hR hl hu
  have he : Questions.aB b - Questions.cB b = (b^8)⁻¹ := by
    rw [Questions.cB,sub_sub_cancel,inv_pow,← pow_mul]
  rw [he] at hR
  rw [Questions.aB,sub_sub_cancel,← div_eq_mul_inv] at hl
  rw [Questions.mB,← div_eq_mul_inv] at hu
  exact raw_cost hρ hP hcomm hb R hD hn hR hl hu hL

theorem double_bound : Questions.Double := by
  intro b hb G S E _ _ _ _ _ _ _ _ ρ P B R hρ hP hcomm hD hn hR hl hu
  have he : Questions.aB b - Questions.cB b = (b^8)⁻¹ := by
    rw [Questions.cB,sub_sub_cancel,inv_pow,← pow_mul]
  rw [he] at hR
  rw [Questions.aB,sub_sub_cancel,← div_eq_mul_inv] at hl
  rw [Questions.mB,← div_eq_mul_inv] at hu
  exact raw_double hρ hP hcomm hb R hD hn hR hl hu

theorem bracket : Questions.Bracket :=
  fun _ _ hb hL => gap_sides hb hL

theorem growing : Questions.Growing :=
  fun _ hL => limit_general hL

theorem single_limit : Questions.SingleLimit :=
  limit_single

theorem double_limit : Questions.DoubleLimit :=
  limit_double

theorem single_sharp : Questions.SingleLimitSharp :=
  fun _ hK => single_barrier hK

theorem double_sharp : Questions.DoubleLimitSharp :=
  fun _ hK => double_barrier hK

theorem finite_test_exact : Questions.Finite :=
  fun _ _ _ _ _ hr ha hs hh => finite_exact hr ha hs hh

theorem locate : Questions.Locate := by
  intro r c L hr hs hh
  have hp := zero_lt_one.trans_le hs
  obtain ⟨t,ht,hm⟩ := minimum_exists hr hp hh
  exact ⟨t,ht,hm,fun _ hi => compare_minimum hr hp hh hm hi⟩

theorem neighbors : Questions.Neighbors :=
  fun _ _ _ _ _ hr ha hs hh _ ht => minimum_price hr ha hs hh ht

theorem half : Questions.Half :=
  fun _ _ _ _ _ hr ha hs =>
    ⟨minimum_one hr (zero_lt_one.trans_le hs),fun hh => two_comparisons hr ha hs hh⟩

#print axioms equation
#print axioms by_count
#print axioms count_sharp
#print axioms any_budget
#print axioms any_sharp
#print axioms long_budget
#print axioms price_sharp
#print axioms cutoff
#print axioms original_bounds
#print axioms original_sharp
#print axioms simple
#print axioms double_bound
#print axioms bracket
#print axioms growing
#print axioms single_limit
#print axioms double_limit
#print axioms single_sharp
#print axioms double_sharp
#print axioms finite_test_exact
#print axioms locate
#print axioms neighbors
#print axioms half

end Proof
