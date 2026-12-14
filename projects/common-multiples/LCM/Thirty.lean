import LCM.Factorial

/-!
The four denominators 2,3,5,30 give integral weights at most one.
Periodicity modulo 30 is handled by arithmetic on a single integer.
-/
noncomputable section
namespace LCM
open Finset Real Chebyshev
open ArithmeticFunction hiding log

theorem expand_ratio {x : ℝ} (a : ℕ) : factorialLog (x / a) =
    ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ((⌊x⌋₊ / d / a : ℕ) : ℝ) := by
  rw [factorial_sum, Nat.floor_div_natCast]
  have hs : Ioc 0 (⌊x⌋₊ / a) ⊆ Ioc 0 ⌊x⌋₊ :=
    Ioc_subset_Ioc_right (Nat.div_le_self _ _)
  have he : ∀ d : ℕ, ⌊x⌋₊ / d / a = ⌊x⌋₊ / a / d := by
    intro d
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d]
  simp_rw [he]
  refine sum_subset hs ?_
  intro d hd hne
  have hd0 := (mem_Ioc.mp hd).1
  have hlt : ⌊x⌋₊ / a < d := lt_of_not_ge (fun h => hne (mem_Ioc.mpr ⟨hd0, h⟩))
  simp [Nat.div_eq_of_lt hlt]

theorem thirty (k : ℕ) : k + k / 30 ≤ k / 2 + k / 3 + k / 5 + 1 := by
  have h : k % 30 < 30 := Nat.mod_lt _ (by norm_num)
  omega

def ratio (x : ℝ) := factorialLog x + factorialLog (x/30) -
  (factorialLog (x/2) + factorialLog (x/3) + factorialLog (x/5))

theorem ratio_le (x : ℝ) : ratio x ≤ psi x := by
  unfold ratio psi
  have h30 := expand_ratio (x := x) 30
  have h2 := expand_ratio (x := x) 2
  have h3 := expand_ratio (x := x) 3
  have h5 := expand_ratio (x := x) 5
  norm_num only [Nat.cast_ofNat] at h30 h2 h3 h5
  rw [factorial_sum, h30, h2, h3, h5, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum (fun d _ => ?_)
  let k := ⌊x⌋₊ / d
  have hk : (k:ℝ) + (↑(k / 30) : ℝ) ≤
      (↑(k / 2) : ℝ) + (↑(k / 3) : ℝ) + (↑(k / 5) : ℝ) + 1 := by
    exact_mod_cast thirty k
  have h := mul_le_mul_of_nonneg_left hk (vonMangoldt_nonneg (n := d))
  dsimp only [k] at h
  linarith

end LCM

