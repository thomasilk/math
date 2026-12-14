# Statements in fourth-powers

[Project](../../projects/fourth-powers/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 5 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.fourth`](../../projects/fourth-powers/Proof.lean#L11)

```lean
Questions.Fourth
```

Local references include [`Questions.Fourth`](../../projects/fourth-powers/Questions.lean#L26).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Fourth : Prop :=
  ∀ (R : ℝ → ℝ) (α A β : ℝ) (N : ℕ), Smoothed R α →
    0 ≤ α → 0 ≤ A → 0 ≤ β → β ≤ 1 → 1 ≤ N →
    (∀ n : ℕ, N ≤ n → R ((n : ℝ) ^ 4) ≤ A * ((n : ℝ) ^ 4) ^ (β - 1)) →
    ∀ z : ℝ, (N : ℝ) ^ 4 ≤ z → R z ≤ A * z ^ (β - 1) + 2 * α / √z
```

</details>

## 2. [`Proof.eventual`](../../projects/fourth-powers/Proof.lean#L15)

```lean
Questions.Eventual
```

Local references include [`Questions.Eventual`](../../projects/fourth-powers/Questions.lean#L32).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Eventual : Prop :=
  ∀ (R : ℝ → ℝ) (α A β : ℝ), Smoothed R α → 0 ≤ α → 1 / 2 ≤ β → β ≤ 1 →
    (∀ᶠ n : ℕ in atTop, R ((n : ℝ) ^ 4) ≤ A * ((n : ℝ) ^ 4) ^ (β - 1)) →
    ∀ᶠ z : ℝ in atTop, R z ≤ (|A| + 2 * α) * z ^ (β - 1)
```

</details>

## 3. [`Proof.sharp`](../../projects/fourth-powers/Proof.lean#L19)

```lean
Questions.Sharp
```

Local references include [`Questions.Sharp`](../../projects/fourth-powers/Questions.lean#L37).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Sharp : Prop :=
  ∃ R : ℝ → ℝ, Smoothed R 1 ∧ (∀ n : ℕ, 1 ≤ n → R ((n : ℝ) ^ 4) = 0) ∧
    ∀ C : ℝ, C < 2 → ∀ X : ℝ, ∃ z, X < z ∧ C < √z * R z
```

</details>

## 4. [`Proof.mesh`](../../projects/fourth-powers/Proof.lean#L21)

```lean
Questions.Mesh
```

Local references include [`Questions.Mesh`](../../projects/fourth-powers/Questions.lean#L41).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Mesh : Prop :=
  ∀ u : ℕ → ℝ, 1 ≤ u 0 → StrictMono u → (∀ X : ℝ, ∃ n, X < u n ^ 4) →
   ((∃ C : ℝ, ∀ R : ℝ → ℝ, Smoothed R 1 → (∀ n, R (u n ^ 4) ≤ 0) →
      ∀ z, u 0 ^ 4 ≤ z → √z * R z ≤ C) ↔
    ∃ D : ℝ, ∀ n : ℕ, u (n + 1) - u n ≤ D)
```

</details>

## 5. [`Proof.local_cell`](../../projects/fourth-powers/Proof.lean#L7)

```lean
Questions.Cell
```

Local references include [`Questions.Cell`](../../projects/fourth-powers/Questions.lean#L20).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Cell : Prop :=
  ∀ (R : ℝ → ℝ) (α A β a b z : ℝ), Smoothed R α → 0 ≤ α → 0 ≤ A →
    0 ≤ β → β ≤ 1 → 0 < a → a < b → a ^ 4 ≤ z → z ≤ b ^ 4 →
    R (a ^ 4) ≤ A * (a ^ 4) ^ (β - 1) → R (b ^ 4) ≤ A * (b ^ 4) ^ (β - 1) →
    R z ≤ A * z ^ (β - 1) + 2 * α * (b - a) ^ 2 / √z
```

</details>
