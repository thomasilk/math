# Statements in weighted-waves

[Project](../../projects/weighted-waves/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 15 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.slice`](../../projects/weighted-waves/Proof.lean#L35)

```lean
Questions.Slice
```

Local references include [`Questions.Slice`](../../projects/weighted-waves/Questions.lean#L62).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Slice : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → ∀ (k : ℕ) (u v : E),
      test k u v = 0 ↔ line (m+k) ‖u-v‖ = 0
```

</details>

## 2. [`Proof.equation`](../../projects/weighted-waves/Proof.lean#L40)

```lean
Questions.Equation
```

Local references include [`Questions.Equation`](../../projects/weighted-waves/Questions.lean#L68).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Equation : Prop :=
  ∀ (n : ℕ) (r : ℝ), 0 < r → (line n r = 0 ↔
    exp (2*I*r) * P n (-(2*I*r)) = P n (2*I*r))
```

</details>

## 3. [`Proof.spacing`](../../projects/weighted-waves/Proof.lean#L45)

```lean
Questions.Spacing
```

Local references include [`Questions.Spacing`](../../projects/weighted-waves/Questions.lean#L72).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Spacing : Prop :=
  ∀ (n : ℕ) (R : ℝ), 0 ≤ R →
    ∃ r : ℝ, R < r ∧ r ≤ R+(n+2 : ℝ)*Real.pi ∧ line n r = 0
```

</details>

## 4. [`Proof.approximation`](../../projects/weighted-waves/Proof.lean#L50)

```lean
Questions.Approximation
```

Local references include [`Questions.Approximation`](../../projects/weighted-waves/Questions.lean#L78).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Approximation : Prop :=
  ∀ {ι E F : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → Fintype.card ι ≤ 2*m+2 →
    ∀ (w : ι → F) (k : ι → ι → ℕ), (∀ i j, k i j = k j i) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∃ z : ι → E, ∀ i j, i ≠ j →
      test (k i j) (z i) (z j) = 0 ∧ ‖w i-w j‖ < ‖z i-z j‖/R ∧
        ‖z i-z j‖/R < ‖w i-w j‖+ε
```

</details>

## 5. [`Proof.every_pattern`](../../projects/weighted-waves/Proof.lean#L55)

```lean
Questions.EveryPattern
```

Local references include [`Questions.EveryPattern`](../../projects/weighted-waves/Questions.lean#L88).

<details>
<summary>Read the definition in the question file</summary>

```lean
def EveryPattern : Prop :=
  ∀ {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → Nonempty (ι ↪ Fin (2*m+2)) →
    ∀ k : ι → ι → ℕ, (∀ i j, k i j = k j i) → feasible E k
```

</details>

## 6. [`Proof.three_powers`](../../projects/weighted-waves/Proof.lean#L61)

```lean
Questions.ThreePowers
```

Local references include [`Questions.ThreePowers`](../../projects/weighted-waves/Questions.lean#L95).

<details>
<summary>Read the definition in the question file</summary>

```lean
def ThreePowers : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 → ∀ u v : E,
      Real.sqrt ((2*m+3 : ℝ)*(2*m+5)) < ‖u-v‖ →
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ mixture 3 a b c u v = 0
```

</details>

## 7. [`Proof.infinite_family`](../../projects/weighted-waves/Proof.lean#L75)

```lean
Questions.InfiniteFamily
```

Local references include [`Questions.InfiniteFamily`](../../projects/weighted-waves/Questions.lean#L102).

<details>
<summary>Read the definition in the question file</summary>

```lean
def InfiniteFamily : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ}, Module.finrank ℝ E = 2*m+1 →
    ∃ z : ℕ → E, Function.Injective z ∧ ∀ i j, i ≠ j →
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ mixture 3 a b c (z i) (z j) = 0
```

</details>

## 8. [`Proof.two_powers`](../../projects/weighted-waves/Proof.lean#L80)

```lean
Questions.TwoPowers
```

Local references include [`Questions.TwoPowers`](../../projects/weighted-waves/Questions.lean#L109).

<details>
<summary>Read the definition in the question file</summary>

```lean
def TwoPowers : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
    Module.finrank ℝ E = 3 →
    ∃ z : ℕ → E, Function.Injective z ∧
      (∃ e : E, ‖e‖ = 1 ∧ ∀ j, z j = (j:ℝ) • ((2*Real.pi) • e)) ∧
      ∀ i j, i ≠ j → ∃ c : ℝ, 0 < c ∧ mixture 2 1 0 c (z i) (z j) = 0
```

</details>

## 9. [`Proof.twisted_roots`](../../projects/weighted-waves/Proof.lean#L85)

```lean
Questions.Discrepancy → Questions.TwistedRoots
```

Local references include [`Questions.Discrepancy`](../../projects/weighted-waves/Questions.lean#L22), [`Questions.TwistedRoots`](../../projects/weighted-waves/Questions.lean#L121).

## 10. [`Proof.positive_roots`](../../projects/weighted-waves/Proof.lean#L90)

```lean
Questions.Discrepancy → Questions.PositiveRoots
```

Local references include [`Questions.Discrepancy`](../../projects/weighted-waves/Questions.lean#L22), [`Questions.PositiveRoots`](../../projects/weighted-waves/Questions.lean#L127).

## 11. [`Proof.unique_power`](../../projects/weighted-waves/Proof.lean#L92)

```lean
Questions.Discrepancy → Questions.UniquePower
```

Local references include [`Questions.Discrepancy`](../../projects/weighted-waves/Questions.lean#L22), [`Questions.UniquePower`](../../projects/weighted-waves/Questions.lean#L130).

## 12. [`Proof.upper`](../../projects/weighted-waves/Proof.lean#L97)

```lean
Questions.Discrepancy → Questions.Upper
```

Local references include [`Questions.Discrepancy`](../../projects/weighted-waves/Questions.lean#L22), [`Questions.Upper`](../../projects/weighted-waves/Questions.lean#L137).

## 13. [`Proof.affinely_independent`](../../projects/weighted-waves/Proof.lean#L102)

```lean
Questions.Discrepancy → Questions.Affine
```

Local references include [`Questions.Discrepancy`](../../projects/weighted-waves/Questions.lean#L22), [`Questions.Affine`](../../projects/weighted-waves/Questions.lean#L144).

## 14. [`Proof.exact_criterion`](../../projects/weighted-waves/Proof.lean#L107)

```lean
Questions.Discrepancy → Questions.ExactCriterion
```

Local references include [`Questions.Discrepancy`](../../projects/weighted-waves/Questions.lean#L22), [`Questions.ExactCriterion`](../../projects/weighted-waves/Questions.lean#L153).

## 15. [`Proof.maximum`](../../projects/weighted-waves/Proof.lean#L113)

```lean
Questions.Discrepancy → Questions.Maximum
```

Local references include [`Questions.Discrepancy`](../../projects/weighted-waves/Questions.lean#L22), [`Questions.Maximum`](../../projects/weighted-waves/Questions.lean#L161).
