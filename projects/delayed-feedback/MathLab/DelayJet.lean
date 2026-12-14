import MathLab.DelayLog
import MathLab.Exceptional

/-! A zero-free return with delayed initial measurements is a single exponential at the permitted degree. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

def test (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) (z : ℂ) : ℂ :=
  1 - response T φ x z

theorem signal_jet (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) (n : ℕ) :
    iteratedDeriv (n+1) (test T φ x) 0 = ((n+1).factorial:ℂ) * -φ ((T^n) x) := by
  have hu := h.response_jet φ x 0 n
  simp only [sub_zero] at hu
  unfold test
  rw [iteratedDeriv_const_sub (Nat.succ_pos n), iteratedDeriv_neg, hu, mul_neg]

theorem one_term (h : Quasi T) (hp : Quasi (T+φ.smulRight x))
    (hs : Disks (d+1) (test T φ x)) (hzero : ∀ j < d, φ ((T^j) x) = 0) :
    ∀ z, response T φ x z = 1 - exp (-φ ((T^d) x)*z^(d+1)) := by
  have hd : Differentiable ℂ (test T φ x) :=
    (differentiable_const _).sub (h.response_diff φ x)
  have hn : ∀ z, test T φ x z ≠ 0 :=
    fun z => sub_ne_zero.mpr ((h.add_iff.mp hp z).symm)
  have he (k : ℕ) (hk : 0 < k) (hle : k < d+1) :
      iteratedDeriv k (test T φ x) 0 = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [signal_jet h, hzero j (by omega), neg_zero, mul_zero]
  have hv := hs.only hd hn (by simp [test,response]) (Nat.succ_pos _) he (signal_jet h φ x d)
  intro z
  rw [← hv z, test, sub_sub_cancel]

end MathLab.Delay
