# Statements in log-digits

[Project](../../projects/log-digits/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 25 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.readable`](../../projects/log-digits/Proof.lean#L26)

```lean
Questions.Readable
```

Local references include [`Questions.Readable`](../../projects/log-digits/Questions.lean#L40).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Readable : Prop :=
  ∀ b : ℕ → ℕ, (∃! t, Names b t) ↔ ∃ B : ℝ, ∀ n, (b n : ℝ) ≤ B
```

</details>

## 2. [`Proof.image`](../../projects/log-digits/Proof.lean#L31)

```lean
Questions.Image
```

Local references include [`Questions.Image`](../../projects/log-digits/Questions.lean#L43).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Image : Prop :=
  ∃! r : ℝ, IsRoot r ∧ (∀ t, (∃ b, Names b t) ↔ r ≤ t) ∧
    (∀ b, Names b r → ∀ i, b i = 0) ∧
    ∀ t, r < t → ∃ G : (ℕ → Bool) → (ℕ → ℕ), Injective G ∧ ∀ a, Names (G a) t
```

</details>

## 3. [`Proof.approximation`](../../projects/log-digits/Proof.lean#L50)

```lean
Questions.Approximation
```

Local references include [`Questions.Approximation`](../../projects/log-digits/Questions.lean#L48).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Approximation : Prop :=
  ∀ r, IsRoot r → ∀ t : ℝ, r ≤ t → ∀ n : ℕ, ∃ b u, Names b u ∧
    (∀ i ≥ n+1, b i = 0) ∧ u ≤ t ∧ (r+2)^(n+1) * (t-u) < 1
```

</details>

## 4. [`Proof.greedy_exists`](../../projects/log-digits/Proof.lean#L75)

```lean
Questions.Greedy
```

Local references include [`Questions.Greedy`](../../projects/log-digits/Questions.lean#L74).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Greedy : Prop := ∀ r, IsRoot r → ∀ t, r ≤ t →
  Reads (fun n => digit r ((shift r)^[n] t)) (fun n => (shift r)^[n] t) ∧
  ∀ n : ℕ, digit r ((shift r)^[n+1] t) ≤ 5
```

</details>

## 5. [`Proof.sharp`](../../projects/log-digits/Proof.lean#L118)

```lean
Questions.Sharp
```

Local references include [`Questions.Sharp`](../../projects/log-digits/Questions.lean#L119).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Sharp : Prop := ∀ r, IsRoot r → ∀ d : ℕ, ∃ t : ℝ, r ≤ t ∧ t ≤ 2 ∧
  (t : ℂ) ∈ rounds d ∧ (shift r)^[d] t = 2 ∧ ((shift r)^[2*d] t : ℂ) ∈ rounds d
```

</details>

## 6. [`Proof.right_prefix`](../../projects/log-digits/Proof.lean#L169)

```lean
Questions.Prefix
```

Local references include [`Questions.Prefix`](../../projects/log-digits/Questions.lean#L125).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Prefix : Prop := ∀ r t, IsRoot r → r ≤ t → ∀ N : ℕ, ∃ u : ℝ, t < u ∧
    ∀ v : ℝ, t < v → v < u → ∀ i < N, greedy r v i = greedy r t i
```

</details>

## 7. [`Proof.periodic`](../../projects/log-digits/Proof.lean#L56)

```lean
Questions.Discrepancy → Questions.Periodic
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Periodic`](../../projects/log-digits/Questions.lean#L54).

## 8. [`Proof.collision`](../../projects/log-digits/Proof.lean#L64)

```lean
Questions.Discrepancy → Questions.Collision
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Collision`](../../projects/log-digits/Questions.lean#L58).

## 9. [`Proof.aperiodic`](../../projects/log-digits/Proof.lean#L67)

```lean
Questions.Discrepancy → Questions.Aperiodic
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Aperiodic`](../../projects/log-digits/Questions.lean#L61).

## 10. [`Proof.recurrence`](../../projects/log-digits/Proof.lean#L70)

```lean
Questions.Discrepancy → Questions.NoRecurrence
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.NoRecurrence`](../../projects/log-digits/Questions.lean#L64).

## 11. [`Proof.two`](../../projects/log-digits/Proof.lean#L80)

```lean
Questions.Discrepancy → Questions.Two
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Two`](../../projects/log-digits/Questions.lean#L78).

## 12. [`Proof.tail_test`](../../projects/log-digits/Proof.lean#L85)

```lean
Questions.Discrepancy → Questions.TailTest
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.TailTest`](../../projects/log-digits/Questions.lean#L89).

## 13. [`Proof.path`](../../projects/log-digits/Proof.lean#L94)

```lean
Questions.Discrepancy → Questions.Path
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Path`](../../projects/log-digits/Questions.lean#L100).

## 14. [`Proof.cutoff`](../../projects/log-digits/Proof.lean#L113)

```lean
Questions.Discrepancy → Questions.Cutoff
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Cutoff`](../../projects/log-digits/Questions.lean#L115).

## 15. [`Proof.profiles`](../../projects/log-digits/Proof.lean#L174)

```lean
Questions.Discrepancy → Questions.Profiles
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Profiles`](../../projects/log-digits/Questions.lean#L148).

## 16. [`Proof.realizations`](../../projects/log-digits/Proof.lean#L179)

```lean
Questions.Discrepancy → Questions.Realizations
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Realizations`](../../projects/log-digits/Questions.lean#L151).

## 17. [`Proof.prediction`](../../projects/log-digits/Proof.lean#L192)

```lean
Questions.Discrepancy → Questions.Prediction
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Prediction`](../../projects/log-digits/Questions.lean#L170).

## 18. [`Proof.returns`](../../projects/log-digits/Proof.lean#L197)

```lean
Questions.Discrepancy → Questions.Returns
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Returns`](../../projects/log-digits/Questions.lean#L173).

## 19. [`Proof.earliest`](../../projects/log-digits/Proof.lean#L203)

```lean
Questions.Discrepancy → Questions.Earliest
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Earliest`](../../projects/log-digits/Questions.lean#L176).

## 20. [`Proof.universal`](../../projects/log-digits/Proof.lean#L208)

```lean
Questions.Discrepancy → Questions.Universal
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Universal`](../../projects/log-digits/Questions.lean#L179).

## 21. [`Proof.classify`](../../projects/log-digits/Proof.lean#L211)

```lean
Questions.Discrepancy → Questions.Classification
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Classification`](../../projects/log-digits/Questions.lean#L181).

## 22. [`Proof.indistinguishable`](../../projects/log-digits/Proof.lean#L214)

```lean
Questions.Discrepancy → Questions.Indistinguishable
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Indistinguishable`](../../projects/log-digits/Questions.lean#L183).

## 23. [`Proof.fixedCount`](../../projects/log-digits/Proof.lean#L217)

```lean
Questions.Discrepancy → Questions.Fixed
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Fixed`](../../projects/log-digits/Questions.lean#L185).

## 24. [`Proof.totalCount`](../../projects/log-digits/Proof.lean#L222)

```lean
Questions.Discrepancy → Questions.Total
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.Total`](../../projects/log-digits/Questions.lean#L188).

## 25. [`Proof.algebraicInput`](../../projects/log-digits/Proof.lean#L227)

```lean
Questions.Discrepancy → Questions.AlgebraicInput
```

Local references include [`Questions.Discrepancy`](../../projects/log-digits/Questions.lean#L22), [`Questions.AlgebraicInput`](../../projects/log-digits/Questions.lean#L191).
