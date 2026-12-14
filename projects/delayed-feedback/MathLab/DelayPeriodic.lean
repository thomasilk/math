import MathLab.DelayMoments
import MathLab.DelayExistence

/-! Exact block-length criterion for any rank-one delayed perturbation at finite lower rate. The zero-response case already has a common subspace at one step. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

theorem quiet (h : Quasi T) (hx : x ≠ 0) (hf : φ ≠ 0)
    (hu : ∀ z, response T φ x z = 0) :
    share T (φ.smulRight x) := by
  have he (n : ℕ) : φ ((T^n) x) = 0 := by
    have a := signal_jet h φ x n
    have hg : test T φ x = fun _ => 1 := funext (fun z => by rw [test, hu, sub_zero])
    rw [hg, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero n)] at a
    have hfct : ((n+1).factorial : ℂ) ≠ 0 := by exact_mod_cast (n+1).factorial_ne_zero
    exact neg_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_left hfct)
  obtain ⟨M,hm,ht,_,ha⟩ := common hx hf he
  refine ⟨M,hm,ht,fun y hy => ?_⟩
  rw [ha y hy]
  exact M.zero_mem

theorem lengths {F : H →L[ℂ] H} (h : lowerRate (T^(d+1)) ≠ ⊤)
    (hr : Module.rank ℂ (LinearMap.range F.toLinearMap) = 1)
    (hz : ∀ j < d, F*T^j*F = 0) (hp : Quasi (T+F)) {r : ℕ} (hn : 0 < r) :
    shareAt T F r ↔ share T F ∨ 1 < r.gcd (d+1) := by
  obtain ⟨x,φ,hx,hf,rfl⟩ := rank_one_representation hr
  have he := fun j hj => (vanish_iff hx hf T j).mp (hz j hj)
  by_cases hb : φ ((T^d) x) = 0
  · have hu : share T (φ.smulRight x) := by
      apply quiet (quasi_of_pow (lowerRate.finite_quasi h)) hx hf
      intro z
      rw [(normal h he hp).1 z, hb, neg_zero, zero_mul, exp_zero, sub_self]
    exact iff_of_true (hu.at_length r) (Or.inl hu)
  exact period_iff hn (Nat.succ_pos d) hx hf (support_iff h he hp hb)

end MathLab.Delay
