import MathLab.DelayNormal

/-! Exact support of the return sequence. Every positive multiple of the delay contributes if the first allowed measurement is nonzero. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

theorem factorial_return (ht : Quasi T) {b : ℂ} (hb : b ≠ 0)
    (hu : ∀ z, response T φ x z = 1 - exp (-b*z)) (k : ℕ) :
    φ ((T^k) x) ≠ 0 := by
  intro he
  have hh : test T φ x = fun z => exp (-b*z) := by
    funext z
    rw [test, hu, sub_sub_cancel]
  have ha := signal_jet ht φ x k
  rw [hh, he, neg_zero, mul_zero] at ha
  simp only [iteratedDeriv_cexp_const_mul, mul_zero, exp_zero, mul_one] at ha
  exact pow_ne_zero _ (neg_ne_zero.mpr hb) ha

theorem support_iff (h : lowerRate (T^(d+1)) ≠ ⊤)
    (hz : ∀ j < d, φ ((T^j) x) = 0) (hp : Quasi (T+φ.smulRight x))
    (hb : φ ((T^d) x) ≠ 0) (k : ℕ) :
    φ ((T^k) x) ≠ 0 ↔ (d+1) ∣ k+1 := by
  have hm := lowerRate.finite_quasi h
  have ht := quasi_of_pow hm
  let f : ℂ → ℂ := fun z => 1-exp (-φ ((T^d) x)*z)
  have he : ∀ z, response T φ x z = f (z^(d+1)) := (normal h hz hp).1
  constructor
  · intro hn
    by_contra hu
    exact hn (sparse (Nat.succ_pos d) ht he k hu)
  rintro ⟨q,hq⟩
  cases q with
  | zero => simp at hq
  | succ j =>
    rw [Nat.mul_succ] at hq
    have hu := factorial_return hm hb (reduce ht hm he) j
    rw [← mul_apply_eq_comp, ← pow_mul, ← pow_add, show (d+1)*j+d = k by omega] at hu
    exact hu

end MathLab.Delay
