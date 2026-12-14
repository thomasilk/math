# Statements in sparse-samples

[Project](../../projects/sparse-samples/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 5 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.samples`](../../projects/sparse-samples/Proof.lean#L11)

```lean
Questions.Samples
```

Local references include [`Questions.Samples`](../../projects/sparse-samples/Questions.lean#L43).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Samples : Prop :=
  ∀ (R : ℝ → ℝ) (p c : ℕ → ℂ) (S : Set ℝ) (β η K : ℝ),
    Summable (fun i => ‖c i‖) → Summable (fun i => ‖c i‖ * √‖p i - 1‖) →
    Approximation R p c → (∀ i, (p i).re ≤ 1) → 0 < η → 0 ≤ K → Net S η K →
    1 / 2 ≤ β → β ≤ 1 → Detection R p β →
    (Observed R S β ↔ ∀ i, (p i).re ≤ β)
```

</details>

## 2. [`Proof.powers`](../../projects/sparse-samples/Proof.lean#L15)

```lean
Questions.Powers
```

Local references include [`Questions.Powers`](../../projects/sparse-samples/Questions.lean#L50).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Powers : Prop :=
  ∀ (R : ℝ → ℝ) (p c : ℕ → ℂ) (β : ℝ) (d : ℕ),
    Summable (fun i => ‖c i‖) → Summable (fun i => ‖c i‖ * √‖p i - 1‖) →
    Approximation R p c → (∀ i, (p i).re ≤ 1) →
    1 / 2 ≤ β → β ≤ 1 → Detection R p β → 0 < d →
    ((∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, R ((n : ℝ) ^ d) ≤ A * ((n : ℝ) ^ d) ^ (β - 1)) ↔
      ∀ i, (p i).re ≤ β)
```

</details>

## 3. [`Proof.critical`](../../projects/sparse-samples/Proof.lean#L19)

```lean
Questions.Critical
```

Local references include [`Questions.Critical`](../../projects/sparse-samples/Questions.lean#L60).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Critical : Prop :=
  ∀ (R : ℝ → ℝ) (p : ℕ → ℂ) (a : ℕ → ℝ) (S : Set ℝ) (η K : ℝ),
    (∀ i, (p i).re = 1 / 2) → (∀ i, 0 ≤ a i) → Summable a → 0 < η → Net S η K →
    Tendsto (fun x => √x * (R x - mainTerm p (fun i => (a i : ℂ)) x)) atTop (𝓝 0) →
    (∀ ε > (0 : ℝ), ∀ᶠ z : ℝ in atTop, z ∈ S → √z * R z ≤ (∑' i, a i) + ε) ∧
    ∀ ε > (0 : ℝ), ∀ X : ℝ, ∃ z ∈ S, X < z ∧ (∑' i, a i) - ε < √z * R z
```

</details>

## 4. [`Proof.off_line`](../../projects/sparse-samples/Proof.lean#L23)

```lean
Questions.OffLine
```

Local references include [`Questions.OffLine`](../../projects/sparse-samples/Questions.lean#L67).

<details>
<summary>Read the definition in the question file</summary>

```lean
def OffLine : Prop :=
  ∀ (R : ℝ → ℝ) (p c : ℕ → ℂ) (S : Set ℝ) (η K : ℝ),
    Summable (fun i => ‖c i‖) → Summable (fun i => ‖c i‖ * √‖p i - 1‖) →
    Approximation R p c → (∀ i, (p i).re ≤ 1) → 0 < η → 0 ≤ K → Net S η K →
    Detection R p (1 / 2) → (∃ i, 1 / 2 < (p i).re) →
    ∀ A X : ℝ, ∃ z ∈ S, X < z ∧ A < √z * R z
```

</details>

## 5. [`Proof.transfer`](../../projects/sparse-samples/Proof.lean#L7)

```lean
Questions.Transfer
```

Local references include [`Questions.Transfer`](../../projects/sparse-samples/Questions.lean#L36).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Transfer : Prop :=
  ∀ (R : ℝ → ℝ) (p c : ℕ → ℂ) (S : Set ℝ) (B β b η K : ℝ),
    Summable (fun i => ‖c i‖) → Summable (fun i => ‖c i‖ * √‖p i - 1‖) →
    Approximation R p c → (∀ i, (p i).re ≤ B) → B ≤ 1 →
    0 ≤ K → Net S η K → 1 / 2 ≤ β → β ≤ 1 → Observed R S β →
    β ≤ b → B - η / 2 ≤ b → Upper R b
```

</details>
