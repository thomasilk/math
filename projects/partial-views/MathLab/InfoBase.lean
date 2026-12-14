module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

/-- A probability law on a finite alphabet, with real-valued masses. -/
structure Law (X : Type) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law
instance : CoeFun (Law A) (fun _ => A → ℝ) := ⟨Law.mass⟩

@[ext] theorem ext {p q : Law A} (h : ∀ x, p x = q x) : p = q := by
  cases p
  cases q
  congr
  exact funext h

theorem sum_mass (p : Law A) : ∑ x, p x = 1 := p.total

theorem bound (p : Law A) (x : A) : p x ≤ 1 :=
  calc p x ≤ ∑ a, p a := single_le_sum (fun a _ => p.nonneg a) (mem_univ x)
       _ = 1 := p.total

theorem some_pos (p : Law A) : ∃ x, 0 < p x := by
  by_contra! h
  have s : (∑ x, p x) ≤ ∑ _ : A, (0 : ℝ) := sum_le_sum fun i _ => h i
  rw [sum_mass, sum_const_zero] at s
  exact one_pos.not_ge s

def pure (a : A) : Law A where
  mass x := if a = x then 1 else 0
  nonneg _ := by split <;> simp
  total := by simp

def map (p : Law A) (f : A → B) : Law B where
  mass b := ∑ a, if f a = b then p a else 0
  nonneg b := sum_nonneg fun a _ => by split <;> simp [p.nonneg]
  total := by rw [sum_comm]; simp [sum_mass]

theorem map_apply (p : Law A) (f : A → B) (b : B) :
    (p.map f) b = ∑ a, if f a = b then p a else 0 := rfl

theorem push (p : Law A) (f : A → B) (g : B → ℝ) :
    ∑ b, (p.map f) b * g b = ∑ a, p a * g (f a) := by
  simp only [map_apply, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

@[simp] theorem map_map (p : Law A) (f : A → B) (g : B → C) :
    (p.map f).map g = p.map (g ∘ f) := by
  ext c
  simpa [map_apply, mul_ite, Function.comp_def] using
    (p.push f (fun b => if g b = c then 1 else 0))

@[simp] theorem map_id (p : Law A) : p.map id = p := by
  ext a
  simp [map_apply]

theorem mass_le (p : Law A) (f : A → B) (x : A) : p x ≤ (p.map f) (f x) := by
  rw [map_apply]
  refine le_trans ?_ (single_le_sum (f := fun a => if f a = f x then p a else 0)
    (fun a _ => ?_) (mem_univ x))
  · simp
  · split <;> simp [p.nonneg]

theorem map_inj (p : Law A) {f : A → B} (hf : Injective f) (x : A) :
    (p.map f) (f x) = p x := by
  simp [map_apply, hf.eq_iff]

def H (p : Law A) : ℝ := ∑ x, Real.negMulLog (p x)

theorem H_eq (p : Law A) : p.H = -∑ x, p x * Real.log (p x) := by
  simp [H, Real.negMulLog_eq_neg]

theorem H_inj (p : Law A) {f : A → B} (hf : Injective f) : (p.map f).H = p.H := by
  rw [H_eq, H_eq, p.push f (fun b => Real.log ((p.map f) b))]
  simp only [map_inj _ hf]

end Law

end MathLab.FiniteInfo

