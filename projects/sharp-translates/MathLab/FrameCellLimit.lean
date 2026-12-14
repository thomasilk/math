import MathLab.FrameBudgetCells
import MathLab.FrameObstructions

/-! A cyclic family approaching the lower endpoint of an affordability
interval rules out every improvement of the scalar test. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

variable {a c m r L p w : ℝ} {t : ℕ}

theorem smaller {u : ℕ} (ht : u ≤ t) (h : hard a c m p t w) : hard a c m p u w := by
  obtain ⟨G,S,E,iG,iF,iC,iS,jS,fS,iE,jE,fE,ρ,P,B,R,hρ,hP,hC,hD,hn,he,hR,hl,hu,hs⟩ := h
  exact ⟨G,S,E,iG,iF,iC,iS,jS,fS,iE,jE,fE,ρ,P,B,R,hρ,hP,hC,hD,hn,he,hR,hl,hu,
    fun J hJ => hs J (hJ.trans ht)⟩

theorem near_cell (hr : 0 < r) (ha : r*a ≤ c) (hL : 0 ≤ L)
    (ht : L*c/r < (t:ℝ)+1) (hw : cell r c L t < w) :
    ∃ p : ℚ, 0 < (p:ℝ) ∧ a*p ≤ 1 ∧ ⌊L/(p:ℝ)⌋₊ ≤ t ∧ guaranteed r c 1 p t < w := by
  let z := L/((t:ℝ)+1)
  have ht' : 0 < (t:ℝ)+1 := by positivity
  have hz : 0 ≤ z := div_nonneg hL ht'.le
  have he : c*z/r = L*c/r/(t+1) := by unfold z; field_simp
  have hl : c*z < r := by
    have hh := (div_lt_one ht').mpr ht
    rw [← he] at hh
    exact (div_lt_one hr).mp hh
  have hh : r*(1-(1-c*z/r)^t) < w := by rw [he]; exact hw
  have f : ContinuousAt (fun p : ℝ => c*p) z := by fun_prop
  have g : ContinuousAt (fun p : ℝ => r*(1-(1-c*p/r)^t)) z := by fun_prop (disch := positivity)
  obtain ⟨p,hp,hpc,hwp⟩ := upper_rat ((f.eventually_lt continuousAt_const hl).and
    (g.eventually_lt continuousAt_const hh))
  have hp' := hz.trans_lt hp
  change c*(p:ℝ) < r at hpc
  refine ⟨p,hp',?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_right ha hp'.le,hpc]
  · apply Nat.le_of_lt_succ
    rw [Nat.floor_lt (div_nonneg hL hp'.le), Nat.cast_succ, div_lt_iff₀ hp']
    linarith only [(div_lt_iff₀ ht').mp hp]
  · rw [guaranteed,mul_one,max_eq_left hpc.le]
    exact hwp

theorem not_payable (hc : 0 < c) (hle : c ≤ a) (ha : a ≤ 1) (hm : a^2 ≤ m)
    (hL : 0 ≤ L) (hw : ¬payable a c (rate a c m) L w) : costly a c m L w := by
  unfold payable at hw
  split at hw
  next h₁ =>
    obtain ⟨p,hp,hpa⟩ := exists_rat_btwn ((lt_div_iff₀ (hc.trans_le hle)).mpr h₁)
    have hp' := hL.trans_lt hp
    have ht : ⌊L/(p:ℝ)⌋₊ ≤ 0 := by
      apply Nat.le_of_lt_succ
      rw [Nat.floor_lt (div_nonneg hL hp'.le),Nat.cast_one,div_lt_one hp']
      exact hp
    have hi : a*p ≤ (1:ℝ) := by
      rw [mul_comm];exact ((lt_div_iff₀ (hc.trans_le hle)).mp hpa).le
    exact cost_from_count hp' (smaller ht (count_obstruction hc hle ha hm hp' hi
      (by simpa [guaranteed] using not_le.mp hw)))
  next _ =>
    push Not at hw
    obtain ⟨t,ht,ht'⟩ := hw
    have h₁ : rate a c m*a ≤ c := by
      rcases hm.eq_or_lt with he|hl
      · rw [← he,flat_rate hc hle,div_mul_cancel₀ _ (hc.trans_le hle).ne']
      exact (sharp_rate hc hle hl).1.slope.le
    obtain ⟨p,hp,hpa,hp',hw'⟩ := near_cell (rate_pos hc hle hm) h₁ hL ht ht'
    exact cost_from_count hp (smaller hp' (count_obstruction hc hle ha hm hp hpa hw'))

end Stars.Two

end MathLab.Fill
