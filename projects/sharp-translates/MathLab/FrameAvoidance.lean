import MathLab.FrameRational
import Mathlib.Data.Nat.Choose.Basic

/-! Counting the choices missed by t labels without replacement. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

theorem step {k n : ℕ} {v : ℝ} (h : (k:ℝ) ≤ v*((n:ℝ)+1)) (hk : k ≤ n+1) :
    (1-v)*((n+1).choose k : ℝ) ≤ (n.choose k : ℝ) := by
  have he : (n.choose k : ℝ) * ((n:ℝ)+1) =
      ((n+1).choose k : ℝ) * ((n:ℝ)+1-k) := by
    have hc := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq n k)
    simpa only [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one] using hc
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n+1 by positivity)
  linarith only [he, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg ((n+1).choose k) : (0:ℝ) ≤ _)]

theorem avoid_count {M k t : ℕ} {v : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hm : t ≤ M)
    (h : (k:ℝ) ≤ v*((M:ℝ)-t)) :
    (1-v)^t * (M.choose k : ℝ) ≤ ((M-t).choose k : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₀ : (k:ℝ) ≤ v*((M:ℝ)-t) := h.trans
      (mul_le_mul_of_nonneg_left (by push_cast; linarith) hv)
    have ht := ih (by omega) h₀
    have hk : (k:ℝ) ≤ (M:ℝ)-t := h₀.trans
      (mul_le_of_le_one_left (by exact sub_nonneg.mpr (by exact_mod_cast (show t ≤ M by omega))) hv')
    let n := M-(t+1)
    have he : M-t = n+1 := by unfold n; omega
    have hd : (M:ℝ)-t = (n:ℝ)+1 := by
      rw [← Nat.cast_sub (by omega : t ≤ M), he, Nat.cast_add,Nat.cast_one]
    rw [hd] at hk h₀
    rw [pow_succ', mul_assoc]
    rw [he] at ht
    exact (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hv')).trans
      (step h₀ (by exact_mod_cast hk))

theorem avoid_large {q R w : ℝ} {t : ℕ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hw : R*(1-(1-q)^t) < w) :
    ∃ B v : ℝ, R*(1-(1-v)^t) < w ∧
    ∀ M k : ℕ, B < M → (k:ℝ) = q*M →
      (1-v)^t * (M.choose k : ℝ) ≤ ((M-t).choose k : ℝ) := by
  rcases hq'.eq_or_lt with he|hl
  · subst q
    refine ⟨0,1,hw,fun M k _ _ => ?_⟩
    cases t with
    | zero => simp
    | succ t => simp
  have hcont : ContinuousAt (fun v : ℝ => R*(1-(1-v)^t)) q := by fun_prop
  obtain ⟨b,hb,hb',hv⟩ := upper_rat ((eventually_lt_nhds hl).and
    (hcont.eventually_lt continuousAt_const hw))
  have hpos : 0 < (b:ℝ) - q := sub_pos.mpr hb
  refine ⟨max (t:ℝ) ((b:ℝ)*t/((b:ℝ)-q)),b,hv,?_⟩
  intro M k hm hk
  obtain ⟨ht,hh⟩ := max_lt_iff.mp hm
  have hi := (div_lt_iff₀ hpos).mp hh
  exact avoid_count (hq.trans hb.le) hb'.le (by exact_mod_cast ht.le)
    (by linarith only [hi,hk])

end Stars.Two

end MathLab.Fill
