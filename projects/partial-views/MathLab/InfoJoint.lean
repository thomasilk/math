module

public import MathLab.InfoBase

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

def prod (p : Law A) (q : Law B) : Law (A × B) where
  mass z := p z.1 * q z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, sum_mass]

@[simp] theorem prod_apply (p : Law A) (q : Law B) (x : A) (y : B) :
    p.prod q (x, y) = p x * q y := rfl

@[simp] theorem H_prod (p : Law A) (q : Law B) : (p.prod q).H = p.H + q.H := by
  rw [H, Fintype.sum_prod_type]
  simp [prod_apply, Real.negMulLog_mul, sum_add_distrib, ← mul_sum, ← sum_mul,
    sum_mass, H]

theorem map_prod (p : Law A) (q : Law B) (f : A → C) (g : B → D) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  ext ⟨x,y⟩
  rw [prod_apply, map_apply, Fintype.sum_prod_type, map_apply, map_apply, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [Prod.map_apply, Prod.mk.injEq, prod_apply]
  by_cases h : f a = x <;> simp [h, mul_ite]

@[simp] theorem fst_prod (p : Law A) (q : Law B) : (p.prod q).map Prod.fst = p := by
  ext x
  rw [map_apply, Fintype.sum_prod_type]
  rw [sum_comm]
  simp [← mul_sum, sum_mass]

@[simp] theorem snd_prod (p : Law A) (q : Law B) : (p.prod q).map Prod.snd = q := by
  ext x
  rw [map_apply, Fintype.sum_prod_type]
  simp [← sum_mul, sum_mass]

/-- Probabilities conditioned on `f = b`. The choice on a null fiber is immaterial. -/
def given (p : Law A) (f : A → B) (b : B) : Law A :=
  if h : (p.map f) b = 0 then p else
  { mass := fun x => (if f x = b then p x else 0) / (p.map f) b
    nonneg := fun x => div_nonneg (by split <;> simp [p.nonneg]) ((p.map f).nonneg _)
    total := by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ h }

theorem given_mass (p : Law A) (f : A → B) (b : B) (x : A) :
    (p.map f) b * p.given f b x = if f x = b then p x else 0 := by
  by_cases h : (p.map f) b = 0
  · rw [h, zero_mul]
    split
    next he => exact le_antisymm (p.nonneg x) ((p.mass_le f x).trans_eq (he ▸ h : _))
    next => rfl
  · simp only [given, dite_eq_right h]
    exact mul_div_cancel₀ _ h

theorem joint_mass (p : Law A) (f : A → B) (g : A → C) (b : B) (c : C) :
    (p.map (fun x => (f x, g x))) (b, c) =
      (p.map f) b * ((p.given f b).map g) c := by
  rw [map_apply, map_apply (p.given _ _), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_ite, given_mass, mul_zero, Prod.mk.injEq]
  by_cases h : g x = c <;> simp [h]

def cond (p : Law A) (g : A → C) (f : A → B) : ℝ :=
  ∑ b, (p.map f) b * ((p.given f b).map g).H

theorem chain (p : Law A) (f : A → B) (g : A → C) :
    (p.map (fun x => (f x, g x))).H = (p.map f).H + p.cond g f := by
  rw [H, Fintype.sum_prod_type, cond, H, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [joint_mass, Real.negMulLog_mul, sum_add_distrib, ← mul_sum, ← sum_mul,
    sum_mass, one_mul, H]

theorem total_push (p : Law A) (f : A → B) (g : A → C) (r : B → C → ℝ) :
    ∑ b, (p.map f) b * ∑ c, ((p.given f b).map g) c * r b c =
    ∑ x, p x * r (f x) (g x) := by
  simp only [push, mul_sum, ← mul_assoc, given_mass, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem cond_eq (p : Law A) (g : A → C) (f : A → B) :
    p.cond g f = -∑ x, p x * Real.log (((p.given f (f x)).map g) (g x)) := by
  simp only [cond, H_eq, mul_neg, sum_neg_distrib]
  rw [total_push p f g (fun b c => Real.log (((p.given f b).map g) c))]

end Law

end MathLab.FiniteInfo

