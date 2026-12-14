# Statements in lower-limit

[Project](../../projects/lower-limit/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 4 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.finite_value`](../../projects/lower-limit/Proof.lean#L9)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T : X →L[ℂ] X), Questions.finiteValue T
```

Local references include [`Questions.finiteValue`](../../projects/lower-limit/Questions.lean#L26).

<details>
<summary>Read the definition in the question file</summary>

```lean
def finiteValue (T : X →L[ℂ] X) : Prop :=
  tau T ≠ ⊤ → spectralRadius ℂ T = 0 ∧
  ∀ (x : X) (ξ : X →L[ℂ] ℂ) (c : ℂ), {z | phi T x ξ z = c}.Finite →
    ∃ (P : ℂ[X]) (a : ℂ), P ≠ 0 ∧ Real.exp 1 * ‖a‖ ≤ (tau T).toReal ∧
      ∀ z, phi T x ξ z - c = P.eval z * Complex.exp (a*z)
```

</details>

## 2. [`Proof.two_point`](../../projects/lower-limit/Proof.lean#L20)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T : X →L[ℂ] X), Questions.twoPoint T
```

Local references include [`Questions.twoPoint`](../../projects/lower-limit/Questions.lean#L32).

<details>
<summary>Read the definition in the question file</summary>

```lean
def twoPoint (T : X →L[ℂ] X) : Prop :=
  tau T ≠ ⊤ → ∀ (x : X) (ξ : X →L[ℂ] ℂ) (α : ℂ), α ≠ 0 →
    (K T (ξ.smulRight x) = {0,α} ↔
      ∃ a : ℂ, a ≠ 0 ∧ Real.exp 1 * ‖a‖ ≤ (tau T).toReal ∧
        ∀ z, phi T x ξ z = α⁻¹ * (1 - Complex.exp (a*z)))
```

</details>

## 3. [`Proof.zero_case`](../../projects/lower-limit/Proof.lean#L25)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T : X →L[ℂ] X), Questions.zeroCase T
```

Local references include [`Questions.zeroCase`](../../projects/lower-limit/Questions.lean#L38).

<details>
<summary>Read the definition in the question file</summary>

```lean
def zeroCase (T : X →L[ℂ] X) : Prop :=
  tau T = 0 → spectralRadius ℂ T = 0 ∧
  (∀ F : X →L[ℂ] X, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 →
    K T F = {0} ∨ K T F = Set.univ) ∧
  (∀ (x : X) (ξ : X →L[ℂ] ℂ),
    (∃ P : ℂ[X], ∀ z, phi T x ξ z = P.eval z) ∨
    (∀ c : ℂ, {z | phi T x ξ z = c}.Infinite))
```

</details>

## 4. [`Proof.no_middle`](../../projects/lower-limit/Proof.lean#L33)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T : X →L[ℂ] X), Questions.noMiddleCorollary T
```

Local references include [`Questions.noMiddleCorollary`](../../projects/lower-limit/Questions.lean#L46).

<details>
<summary>Read the definition in the question file</summary>

```lean
def noMiddleCorollary (T : X →L[ℂ] X) : Prop :=
  tau T = 0 → ¬FiniteDimensional ℂ X →
    (∀ M : Submodule ℂ X, IsClosed (M : Set X) →
      (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤) →
    ∀ F : X →L[ℂ] X, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 →
      spectralRadius ℂ (T + F) ≠ 0 ∧
      {c : ℂ | c ≠ 0 ∧ ∃ y : X, y ≠ 0 ∧ (T + F) y = c • y}.Infinite
```

</details>
