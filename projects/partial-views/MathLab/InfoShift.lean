module

public import MathLab.InfoMinimax

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

theorem avg_square (p : Law A) (g : A → ℝ) : (p.avg g)^2 ≤ p.avg (fun a => (g a)^2) := by
  have h := sum_nonneg (s := univ) fun a _ => mul_nonneg (p.nonneg a) (sq_nonneg (g a-p.avg g))
  have he : ∑ a, p a * (g a - p.avg g)^2 =
      p.avg (fun a => (g a)^2) - 2 * (p.avg g) * (p.avg g) + (p.avg g)^2 := by
    calc _ = ∑ a, (p a * (g a)^2 - 2 * p.avg g * (p a * g a) + p a * (p.avg g)^2) :=
            sum_congr rfl fun a _ => by ring
         _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_mass, one_mul]; rfl
  rw [he] at h
  linarith only [h]

/-- Remove equal positive masses from two distinct atoms and redistribute
each mass according to a specified probability law. -/
theorem shift (p u v : Law A) (a b : A) (hne : a ≠ b) (ha : 0 < p a) (hb : 0 < p b) :
    ∃ q : Law A, ∃ t : ℝ, 0 < t ∧ ∀ g : A → ℝ,
      q.avg g = p.avg g + t * (u.avg g + v.avg g - (g a + g b)) := by
  let t := min (p a) (p b)
  have ht : 0 < t := lt_min ha hb
  let m : A → ℝ := fun x => p x + t * (u x + v x - (pure a x + pure b x))
  have hm (x : A) : 0 ≤ m x := by
    have h0 := mul_nonneg ht.le (add_nonneg (u.nonneg x) (v.nonneg x))
    by_cases h : x = a
    · subst x
      simp [m, pure, hne.symm]
      linarith only [show t ≤ p a from min_le_left _ _, h0]
    by_cases h' : x = b
    · subst x
      simp [m, pure, hne]
      linarith only [show t ≤ p b from min_le_right _ _, h0]
    · simp only [m, pure, ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm h'), add_zero, sub_zero]
      exact add_nonneg (p.nonneg _) h0
  have he (g : A → ℝ) : ∑ x, m x * g x = p.avg g +
      t * (u.avg g + v.avg g - (g a + g b)) := by
    calc _ = ∑ x, (p x * g x + t * (u x * g x + v x * g x -
              (pure a x * g x + pure b x * g x))) := sum_congr rfl fun x _ => by dsimp [m];ring
         _ = _ := by
           rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_add_distrib]
           simp [pure, ite_mul, avg]
  have ht' : ∑ x, m x = 1 := by
    simpa [avg_const] using he (fun _ => 1)
  exact ⟨⟨m,hm,ht'⟩, t, ht, he⟩

end Law

theorem spread_square {s t u v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h1 : s < u) (h2 : t < u) (h3 : s + t ≤ u + v) : s^2 + t^2 < u^2 + v^2 := by
  rcases le_total u (s+t) with h|h
  · have he : (s+t-u)^2 ≤ v^2 :=
      (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
    linarith only [he, mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
  · rcases h.eq_or_lt with h'|h'
    · subst u
      linarith only [sq_nonneg v, mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
    · have h4 := (sq_lt_sq₀ (add_nonneg hs ht) ((add_nonneg hs ht).trans h)).mpr h'
      linarith only [h4, mul_nonneg hs ht, sq_nonneg v]

end MathLab.FiniteInfo

