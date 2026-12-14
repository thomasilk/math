# Statements in common-multiples

[Project](../../projects/common-multiples/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 8 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.every`](../../projects/common-multiples/Proof.lean#L10)

```lean
Questions.Every
```

Local references include [`Questions.Every`](../../projects/common-multiples/Questions.lean#L16).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Every : Prop :=
  RiemannHypothesis ↔ ∀ n : ℕ, 4 ≤ n → Greater n
```

</details>

## 2. [`Proof.eventually`](../../projects/common-multiples/Proof.lean#L12)

```lean
Questions.Eventually
```

Local references include [`Questions.Eventually`](../../projects/common-multiples/Questions.lean#L19).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Eventually : Prop :=
  RiemannHypothesis ↔ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Greater n
```

</details>

## 3. [`Proof.cutoff`](../../projects/common-multiples/Proof.lean#L15)

```lean
Questions.Cutoff
```

Local references include [`Questions.Cutoff`](../../projects/common-multiples/Questions.lean#L22).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Cutoff : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 4 → product n < 2 ^ (n ^ 3)
```

</details>

## 4. [`Proof.tail_all`](../../projects/common-multiples/Proof.lean#L17)

```lean
(∃ N, ∀ (n : ℕ), N ≤ n → Questions.Greater n) ↔ ∀ (n : ℕ), 4 ≤ n → Questions.Greater n
```

Local references include [`Questions.Greater`](../../projects/common-multiples/Questions.lean#L13).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Greater (n : ℕ) : Prop :=
  2 ^ (n ^ 3) < product n
```

</details>

## 5. [`Proof.separation`](../../projects/common-multiples/Proof.lean#L20)

```lean
Questions.Separation
```

Local references include [`Questions.Separation`](../../projects/common-multiples/Questions.lean#L31).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Separation : Prop :=
  RiemannHypothesis ↔ ∀ n : ℕ, 5 ≤ n → 2 ^ (6*n^3 + n^2) < product n ^ 6
```

</details>

## 6. [`Proof.sharp`](../../projects/common-multiples/Proof.lean#L30)

```lean
Questions.Sharp
```

Local references include [`Questions.Sharp`](../../projects/common-multiples/Questions.lean#L35).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Sharp : Prop :=
  RiemannHypothesis ↔ ∀ n : ℕ, 5 ≤ n →
    product 4 ^ (n^2) * 2 ^ (16*n^3) < product n ^ 16 * 2 ^ (64*n^2)
```

</details>

## 7. [`Proof.swings`](../../projects/common-multiples/Proof.lean#L44)

```lean
Questions.Swings
```

Local references include [`Questions.Swings`](../../projects/common-multiples/Questions.lean#L40).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Swings : Prop :=
  (¬RiemannHypothesis) ↔ ∀ k N : ℕ, ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
    2 ^ (m^3 + k*m^2) < product m ∧ product n * 2 ^ (k*n^2) < 2 ^ (n^3)
```

</details>

## 8. [`LCM.oscillate`](../../projects/common-multiples/LCM/Rate.lean#L54)

```lean
∀ {s : ℂ},
  riemannZeta s = 0 →
    ∀ {r : ℝ},
      1 / 2 ≤ r →
        r < s.re →
          ∀ {A : ℝ},
            0 ≤ A →
              ∀ (N : ℕ),
                ∃ m n,
                  N ≤ m ∧
                    N ≤ n ∧
                      A * (↑m ^ 2) ^ r * ↑m < LCM.excess m ∧
                        LCM.excess n < -(A * (↑n ^ 2) ^ r * ↑n)
```

Local references include [`LCM.excess`](../../projects/common-multiples/LCM/Margin.lean#L13).
