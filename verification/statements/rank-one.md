# Statements in rank-one

[Project](../../projects/rank-one/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 2 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.example_on_l2`](../../projects/rank-one/Proof.lean#L21)

```lean
Question.counterexample
```

Local references include [`Question.counterexample`](../../projects/rank-one/Question.lean#L22).

<details>
<summary>Read the definition in the question file</summary>

```lean
def counterexample : Prop :=
  ∃ T : L2 →L[ℂ] L2, ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
    (∀ M : Submodule ℂ L2, IsClosed (M : Set L2) →
      (∀ v ∈ M, T v ∈ M) → M = ⊥ ∨ M = ⊤) ∧
    ∀ F : L2 →L[ℂ] L2, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 →
      spectralRadius ℂ (T + F) ≠ 0 ∧
      {c : ℂ | c ≠ 0 ∧ ∃ y : L2, y ≠ 0 ∧ (T + F) y = c • y}.Infinite
```

</details>

## 2. [`Proof.negative_answer`](../../projects/rank-one/Proof.lean#L31)

```lean
¬Question.universal
```

Local references include [`Question.universal`](../../projects/rank-one/Question.lean#L14).

<details>
<summary>Read the definition in the question file</summary>

```lean
def universal : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X],
    ¬FiniteDimensional ℂ X → ∀ T : X →L[ℂ] X, spectralRadius ℂ T = 0 →
    ∃ F : X →L[ℂ] X, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 ∧
      spectralRadius ℂ (T + F) = 0
```

</details>
