# Statements in message-in-two

[Project](../../projects/message-in-two/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 9 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.seedValue`](../../projects/message-in-two/Proof.lean#L39)

```lean
Questions.SeedValue
```

Local references include [`Questions.SeedValue`](../../projects/message-in-two/Questions.lean#L32).

<details>
<summary>Read the definition in the question file</summary>

```lean
def SeedValue : Prop :=
  ∀ m : ℕ, ∀ a : ℕ → ℕ, (∀ i, a i < m) → ∃! s, Reads a s
```

</details>

## 2. [`Proof.singleWord`](../../projects/message-in-two/Proof.lean#L44)

```lean
Questions.SingleWord
```

Local references include [`Questions.SingleWord`](../../projects/message-in-two/Questions.lean#L35).

<details>
<summary>Read the definition in the question file</summary>

```lean
def SingleWord : Prop :=
  ∀ (m : ℕ) (a : ℕ → ℕ) (s t : ℝ), 0 < m → (∀ i, a i < m) → Reads a s →
    ((∃ b, Reads b t ∧ Conveys m a b) ↔ s ≤ t)
```

</details>

## 3. [`Proof.atEquality`](../../projects/message-in-two/Proof.lean#L49)

```lean
Questions.AtEquality
```

Local references include [`Questions.AtEquality`](../../projects/message-in-two/Questions.lean#L39).

<details>
<summary>Read the definition in the question file</summary>

```lean
def AtEquality : Prop :=
  ∀ (m : ℕ) (a b : ℕ → ℕ) (s : ℝ),
    Reads a s → Reads b s → Conveys m a b → a = b
```

</details>

## 4. [`Proof.above`](../../projects/message-in-two/Proof.lean#L53)

```lean
Questions.Above
```

Local references include [`Questions.Above`](../../projects/message-in-two/Questions.lean#L43).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Above : Prop :=
  ∀ (m : ℕ) (a : ℕ → ℕ) (s t : ℝ), 0 < m → (∀ i, a i < m) → Reads a s → s < t →
    ∃ g : (ℕ → Bool) → (ℕ → ℕ), Function.Injective g ∧
      ∀ c, Reads (g c) t ∧ Conveys m a (g c)
```

</details>

## 5. [`Proof.thresholdTest`](../../projects/message-in-two/Proof.lean#L58)

```lean
Questions.Threshold
```

Local references include [`Questions.Threshold`](../../projects/message-in-two/Questions.lean#L48).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Threshold : Prop :=
  ∀ (m : ℕ) (t : ℝ), 0 < m → 0 < t →
    (Every m t ↔ (m+1:ℝ) ≤ Real.exp t - t)
```

</details>

## 6. [`Proof.alphabet`](../../projects/message-in-two/Proof.lean#L62)

```lean
Questions.Alphabet
```

Local references include [`Questions.Alphabet`](../../projects/message-in-two/Questions.lean#L52).

## 7. [`Proof.prices`](../../projects/message-in-two/Proof.lean#L66)

```lean
Questions.Prices
```

Local references include [`Questions.Prices`](../../projects/message-in-two/Questions.lean#L55).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Prices : Prop :=
  ∀ m B k, 0 < m → (Delay m B k ↔ m ≤ 4 ∧
    (if m = 1 then 5 else if m = 2 then 29 else
     if m = 3 then (if k = 0 then 111 else 110)
     else (if k = 0 then 374 else 371)) ≤ B)
```

</details>

## 8. [`Proof.allFuture`](../../projects/message-in-two/Proof.lean#L70)

```lean
Questions.AllFuture
```

Local references include [`Questions.AllFuture`](../../projects/message-in-two/Questions.lean#L61).

## 9. [`Proof.noMessage`](../../projects/message-in-two/Proof.lean#L74)

```lean
Questions.NoMessage
```

Local references include [`Questions.NoMessage`](../../projects/message-in-two/Questions.lean#L63).

<details>
<summary>Read the definition in the question file</summary>

```lean
def NoMessage : Prop :=
  ∀ B, (∃ b, Reads b 2 ∧ ∀ i, b i ≤ B) ↔ 5 ≤ B
```

</details>
