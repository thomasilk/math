import LCM.Grid
import LCM.Strip

/-!
For any 1/2 ≤ r < 1 an eventual bound on either side at the scale
n · (n²)^r excludes all zeta zeros strictly to the right of r.
-/
noncomputable section
namespace LCM
open Real

theorem grid_power {x r y : ℝ} (hx : 1 ≤ x) (hr : 1/2 ≤ r) (hr' : r ≤ 1)
    (hy : 0 ≤ y) (hu : y ≤ 2*√x) : (y^2)^r ≤ 4*x^r := by
  have hx0 := zero_le_one.trans hx
  have h2 : y^2 ≤ 4*x := by nlinarith [Real.sq_sqrt hx0]
  have h4 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hr'
  rw [Real.rpow_one] at h4
  calc
    _ ≤ (4*x)^r := Real.rpow_le_rpow (by positivity) h2 (by linarith)
    _ = (4:ℝ)^r*x^r := Real.mul_rpow (by norm_num) hx0
    _ ≤ 4*x^r := mul_le_mul_of_nonneg_right h4 (by positivity)

theorem signed_to_real {e r A : ℝ} (he : e = 1 ∨ e = -1) (hr : 1/2 ≤ r) (hr' : r ≤ 1)
    (hA : 0 ≤ A) {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → -e * excess n ≤ A * ((n:ℝ)^2)^r * n)
    {x : ℝ} (hx : 1 ≤ x) :
    e * deficit x ≤ (4*A + 17 + 7*N) * x^r := by
  have hx0 := zero_le_one.trans hx
  have hs : √x ≤ x^r := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx hr
  have ht := Real.sqrt_nonneg x
  have hp := ht.trans hs
  obtain ⟨n, hn, hl, hu, hg⟩ := step hx he
  by_cases hN : N ≤ n
  · have hb := square_signed hn he (h n hN)
    have hq := grid_power hx hr hr' (Nat.cast_nonneg n) hu
    linarith only [hb, hg, hu, hs, mul_le_mul_of_nonneg_left hq hA,
      mul_nonneg (Nat.cast_nonneg N) hp]
  · have hsmall : √x ≤ N := hl.le.trans (by exact_mod_cast Nat.lt_of_not_ge hN)
    have hq : x ≤ N * x^r := by
      exact (Real.mul_self_sqrt hx0).symm.le.trans (mul_le_mul hsmall hs ht (Nat.cast_nonneg _))
    linarith only [rough hx0 he, hq, hp, mul_nonneg hA hp]

theorem signed_zero_free {e r A : ℝ} (he : e = 1 ∨ e = -1) (hr : 1/2 ≤ r) (hr' : r < 1)
    (hA : 0 ≤ A) {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → -e * excess n ≤ A * ((n:ℝ)^2)^r * n)
    {s : ℂ} (hs : r < s.re) : riemannZeta s ≠ 0 := by
  have he0 : e ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  let p : Test := ⟨4*A+17+7*N, r, e, hr, hr', he0⟩
  have hv : valid p := fun _ hx => signed_to_real he hr hr'.le hA h hx.le
  exact hv.zero_free hs

theorem oscillate {s : ℂ} (hz : riemannZeta s = 0)
    {r : ℝ} (hr : 1/2 ≤ r) (hs : r < s.re) {A : ℝ} (hA : 0 ≤ A) (N : ℕ) :
    ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧ A * ((m:ℝ)^2)^r * m < excess m ∧
      excess n < -(A * ((n:ℝ)^2)^r * n) := by
  have hr' : r < 1 := hs.trans (lt_of_not_ge (fun hh => riemannZeta_ne_zero_of_one_le_re hh hz))
  have hl : ∃ m : ℕ, N ≤ m ∧ A * ((m:ℝ)^2)^r * m < excess m := by
    by_contra! h
    apply signed_zero_free (e := -1) (Or.inr rfl) hr hr' hA (N := N) _ hs hz
    simpa using h
  have hu : ∃ n : ℕ, N ≤ n ∧ excess n < -(A * ((n:ℝ)^2)^r * n) := by
    by_contra! h
    apply signed_zero_free (e := 1) (Or.inl rfl) hr hr' hA (N := N) _ hs hz
    intro n hn
    linarith [h n hn]
  obtain ⟨m, hm, hl⟩ := hl
  obtain ⟨n, hn, hu⟩ := hu
  exact ⟨m, n, hm, hn, hl, hu⟩

end LCM

