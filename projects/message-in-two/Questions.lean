module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace Questions

/-! This file states the questions using only the real exponential and
elementary data types. Indexing starts at 0. -/

def Reads (b : ℕ → ℕ) (t : ℝ) : Prop :=
  ∃ x : ℕ → ℝ, (∃ C, ∀ i, x i ≤ C) ∧
    (∀ i, 0 < x i ∧ Real.exp (x i) = x (i+1) + (b i + 2:ℝ)) ∧ x 0 = t

def Conveys (m : ℕ) (a b : ℕ → ℕ) : Prop := ∀ i, b i % m = a i

def Every (m : ℕ) (t : ℝ) :=
  ∀ a : ℕ → ℕ, (∀ i, a i < m) → ∃ b, Reads b t ∧ Conveys m a b

def Writes (m B : ℕ) (a b : ℕ → ℕ) :=
  Reads b 2 ∧ Conveys m a b ∧ ∀ i, b i ≤ B

def Unlimited (m B : ℕ) := ∀ a, (∀ i, a i < m) → ∃ b, Writes m B a b

def Delay (m B k : ℕ) : Prop :=
  ∃ f : (ℕ → ℕ) → (ℕ → ℕ),
    (∀ a, (∀ i, a i < m) → Writes m B a (f a)) ∧
    ∀ a c : ℕ → ℕ, (∀ i, a i < m) → (∀ i, c i < m) →
      ∀ n, (∀ i, i ≤ n+k → a i = c i) → f a n = f c n

def SeedValue : Prop :=
  ∀ m : ℕ, ∀ a : ℕ → ℕ, (∀ i, a i < m) → ∃! s, Reads a s

def SingleWord : Prop :=
  ∀ (m : ℕ) (a : ℕ → ℕ) (s t : ℝ), 0 < m → (∀ i, a i < m) → Reads a s →
    ((∃ b, Reads b t ∧ Conveys m a b) ↔ s ≤ t)

def AtEquality : Prop :=
  ∀ (m : ℕ) (a b : ℕ → ℕ) (s : ℝ),
    Reads a s → Reads b s → Conveys m a b → a = b

def Above : Prop :=
  ∀ (m : ℕ) (a : ℕ → ℕ) (s t : ℝ), 0 < m → (∀ i, a i < m) → Reads a s → s < t →
    ∃ g : (ℕ → Bool) → (ℕ → ℕ), Function.Injective g ∧
      ∀ c, Reads (g c) t ∧ Conveys m a (g c)

def Threshold : Prop :=
  ∀ (m : ℕ) (t : ℝ), 0 < m → 0 < t →
    (Every m t ↔ (m+1:ℝ) ≤ Real.exp t - t)

def Alphabet : Prop := ∀ m, 0 < m → (Every m 2 ↔ m ≤ 4)

/-- The bounds count the highest digit allowed, including both endpoints. -/
def Prices : Prop :=
  ∀ m B k, 0 < m → (Delay m B k ↔ m ≤ 4 ∧
    (if m = 1 then 5 else if m = 2 then 29 else
     if m = 3 then (if k = 0 then 111 else 110)
     else (if k = 0 then 374 else 371)) ≤ B)

def AllFuture : Prop := ∀ m B, 0 < m → (Unlimited m B ↔ Delay m B 1)

def NoMessage : Prop :=
  ∀ B, (∃ b, Reads b 2 ∧ ∀ i, b i ≤ B) ↔ 5 ≤ B

end Questions

