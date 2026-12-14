module

public import MathLab.InfoCompact
public import MathLab.InfoUniform

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

def avg (p : Law A) (g : A → ℝ) : ℝ := ∑ a, p a * g a

theorem continuous_avg (g : A → ℝ) : Continuous fun p : Law A => p.avg g :=
  continuous_finsetSum _ fun a _ => (continuous_mass a).mul continuous_const

def toward (p : Law A) (a : A) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : Law A where
  mass x := (1-t) * p x + t * pure a x
  nonneg x := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (p.nonneg _))
    (mul_nonneg ht ((pure a).nonneg _))
  total := by simp [sum_add_distrib, ← mul_sum, sum_mass]

theorem avg_toward (p : Law A) (a : A) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (g : A → ℝ) :
    (p.toward a t ht hu).avg g = (1-t) * p.avg g + t * g a := by
  simp [avg, toward, pure, add_mul, mul_assoc, ite_mul, sum_add_distrib, ← mul_sum]

theorem avg_const (p : Law A) (r : ℝ) : p.avg (fun _ => r) = r := p.weighted_const _ _ (by simp)

theorem avg_sub (p : Law A) (g h : A → ℝ) :
    p.avg (fun a => g a - h a) = p.avg g - p.avg h := by
  simp only [avg, mul_sub, sum_sub_distrib]

end Law

namespace Minimax

/-- Squared distance of the expected vector to the negative orthant. -/
def loss (v : I → A → ℝ) (p : Law A) : ℝ :=
  ∑ i, max (p.avg (v i)) 0 ^ 2

theorem continuous_loss (v : I → A → ℝ) : Continuous (loss v) :=
  continuous_finsetSum _ fun i _ => ((Law.continuous_avg (v i)).max continuous_const).pow _

private theorem one_coord (x y t : ℝ) (ht : t ≤ 1) :
    max ((1-t)*x + t*y) 0 ^ 2 ≤
      (1-t)^2 * max x 0 ^ 2 + 2*(1-t)*t * (max x 0 * y) + t^2 * y^2 := by
  have e : (1-t)^2 * max x 0 ^ 2 + 2*(1-t)*t * (max x 0 * y) + t^2 * y^2 =
      ((1-t)*max x 0 + t*y)^2 := by ring
  rw [e]
  rcases le_total ((1-t)*x+t*y) 0 with h|h
  · rw [max_eq_right h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · have he := add_le_add (mul_le_mul_of_nonneg_left (le_max_left x (0:ℝ))
        (sub_nonneg.mpr ht)) (le_refl (t*y))
    rw [max_eq_left h]
    exact (sq_le_sq₀ h (h.trans he)).mpr he

theorem descent (v : I → A → ℝ) (p : Law A) (a : A)
    (ha : ∑ i, max (p.avg (v i)) 0 * v i a ≤ 0) (h : 0 < loss v p) :
    ∃ q, loss v q < loss v p := by
  let x := loss v p
  let y := ∑ i, (v i a)^2
  have hy : 0 ≤ y := sum_nonneg fun _ _ => sq_nonneg _
  have hx : 0 < x := h
  let t := x / (x+y)
  have hxy : 0 < x + y := add_pos_of_pos_of_nonneg hx hy
  have ht : 0 < t := div_pos hx hxy
  have hu : t ≤ 1 := (div_le_one hxy).mpr (le_add_of_nonneg_right hy)
  have he : t * (x+y) = x := div_mul_cancel₀ x hxy.ne'
  refine ⟨p.toward a t ht.le hu, ?_⟩
  have hb := sum_le_sum (s := univ) fun i _ => one_coord (p.avg (v i)) (v i a) t hu
  simp only [sum_add_distrib, ← mul_sum] at hb
  have hh : 2*(1-t)*t * (∑ i, max (p.avg (v i)) 0 * v i a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr hu)) ht.le) ha
  simp only [loss, Law.avg_toward]
  refine lt_of_le_of_lt hb ?_
  change (1-t)^2 * x + _ + t^2 * y < x
  linarith only [hh, congrArg (t * ·) he, mul_pos ht hx]

/-- Finite separation in game form. A nonnegative price test for every
direction is equivalent to one mixture meeting all coordinate bounds at once. -/
theorem mix_exists [Nonempty A] (v : I → A → ℝ)
    (h : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∃ a, ∑ i, w i * v i a ≤ 0) :
    ∃ p : Law A, ∀ i, p.avg (v i) ≤ 0 := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨p, _, hp⟩ := Law.simplex.exists_isMinOn
    ⟨Law.pure a, Set.mem_univ _⟩ (continuous_loss v).continuousOn
  refine ⟨p, fun i => ?_⟩
  by_contra! hi
  have hl : 0 < loss v p := (sq_pos_of_pos (hi.trans_le (le_max_left _ _))).trans_le
    (single_le_sum (f := fun j => max (p.avg (v j)) 0 ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  obtain ⟨b,hb⟩ := h (fun j => max (p.avg (v j)) 0) (fun _ => le_max_right _ _)
  obtain ⟨q,hq⟩ := descent v p b hb hl
  exact hq.not_ge (hp (Set.mem_univ q))

end Minimax

end MathLab.FiniteInfo

