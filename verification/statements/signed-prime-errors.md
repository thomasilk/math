# Statements in signed-prime-errors

[Project](../../projects/signed-prime-errors/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 4 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.blocks`](../../projects/signed-prime-errors/Proof.lean#L8)

```lean
Questions.Blocks
```

Local references include [`Questions.Blocks`](../../projects/signed-prime-errors/Questions.lean#L21).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Blocks : Prop :=
  ∀ (F : ℝ → ℝ) (g c : ℕ → ℝ) (b : ℝ) (k : ℕ) (U : Set ℝ),
    Summable (fun i => |c i|) →
    Tendsto (fun x => F x - wave g c x) atTop (𝓝 0) →
    1 < b → U ∈ 𝓝 (wave g c (b ^ k)) → frequent (fun n => F (b ^ n) ∈ U)
```

</details>

## 2. [`Proof.certify`](../../projects/signed-prime-errors/Proof.lean#L12)

```lean
Questions.Certify
```

Local references include [`Questions.Certify`](../../projects/signed-prime-errors/Questions.lean#L32).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Certify : Prop :=
  ∀ (r : ℕ) (F : ℝ → ℝ) (α δ a b : ℝ) (l u A B : Fin r → ℝ),
    0 ≤ α → 0 ≤ δ →
    (∀ x, a ≤ x → x ≤ b → ∃ i, x ∈ Set.Icc (l i) (u i)) →
    (∀ i, 0 < l i) →
    (∀ i, δ * √(u i) < edge α (A i) (B i) (l i)) →
    (∀ i, δ * √(u i) < edge α (A i) (B i) (u i)) →
    (∀ i x, x ∈ Set.Icc (l i) (u i) → edge α (A i) (B i) x ≤ F x * √x) →
    ∀ x, a ≤ x → x ≤ b → δ < F x
```

</details>

## 3. [`Proof.signs`](../../projects/signed-prime-errors/Proof.lean#L16)

```lean
Questions.Signs
```

Local references include [`Questions.Signs`](../../projects/signed-prime-errors/Questions.lean#L42).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Signs : Prop :=
  ∀ (F : ℝ → ℝ) (g c : ℕ → ℝ) (b : ℝ),
    Summable (fun i => |c i|) →
    Tendsto (fun x => F x - wave g c x) atTop (𝓝 0) →
    wave g c 1 < -(912/100) →
    (∀ x, 10000 ≤ x → x ≤ 1000000000 → 3/1000 < wave g c x) →
    1 < b → b ≤ 1000000000 →
    frequent (fun n => F (b ^ n) < -(912/100)) ∧ frequent (fun n => 3/1000 < F (b ^ n))
```

</details>

## 4. [`Proof.binary`](../../projects/signed-prime-errors/Proof.lean#L21)

```lean
Questions.Binary
```

Local references include [`Questions.Binary`](../../projects/signed-prime-errors/Questions.lean#L51).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Binary : Prop :=
  ∀ (F : ℝ → ℝ) (g c : ℕ → ℝ),
    Summable (fun i => |c i|) →
    Tendsto (fun x => F x - wave g c x) atTop (𝓝 0) →
    234/1000 < wave g c (2 ^ 19) → frequent (fun n => 234/1000 < F (2 ^ n))
```

</details>
