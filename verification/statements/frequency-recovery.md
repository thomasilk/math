# Statements in frequency-recovery

[Project](../../projects/frequency-recovery/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 8 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.recovery`](../../projects/frequency-recovery/Proof.lean#L33)

```lean
Questions.Recovery
```

Local references include [`Questions.Recovery`](../../projects/frequency-recovery/Questions.lean#L83).

## 2. [`Proof.equivalence`](../../projects/frequency-recovery/Proof.lean#L49)

```lean
Questions.Equivalence
```

Local references include [`Questions.Equivalence`](../../projects/frequency-recovery/Questions.lean#L85).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Equivalence : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℝ), 0 < d → (∀ i, 0 ≤ a i) → (Recover a ↔ Good a)
```

</details>

## 3. [`Proof.rate`](../../projects/frequency-recovery/Proof.lean#L54)

```lean
Questions.ExactRate
```

Local references include [`Questions.ExactRate`](../../projects/frequency-recovery/Questions.lean#L88).

<details>
<summary>Read the definition in the question file</summary>

```lean
def ExactRate : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℝ) (σ : ℝ), 0 < σ → σ ≤ (d : ℝ) →
    (Rate a σ ↔ ∃ L : ℝ, 1 ≤ L ∧ Lower a L (1 / σ))
```

</details>

## 4. [`Proof.obstruction`](../../projects/frequency-recovery/Proof.lean#L59)

```lean
Questions.Obstruction
```

Local references include [`Questions.Obstruction`](../../projects/frequency-recovery/Questions.lean#L92).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Obstruction : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℝ) (σ : ℝ), 0 < d → Rate a σ → σ ≤ (d : ℝ)
```

</details>

## 5. [`Proof.lattice`](../../projects/frequency-recovery/Proof.lean#L64)

```lean
Questions.Lattice
```

Local references include [`Questions.Lattice`](../../projects/frequency-recovery/Questions.lean#L95).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Lattice : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℝ) (M : ℝ), 0 ≤ M →
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ (2 + 4 * π * d * M) ^ d ∧
      ∀ (k : ℕ) (p t : Fin k → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, in_grid a M (t i)) →
        1 / (2 * (2 + 4 * π * d * M) ^ d) ≤ ∑ i, p i * sample q (t i)
```

</details>

## 6. [`Proof.copies`](../../projects/frequency-recovery/Proof.lean#L68)

```lean
Questions.Copies
```

Local references include [`Questions.Copies`](../../projects/frequency-recovery/Questions.lean#L104).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Copies : Prop :=
  ∀ (d : ℕ) (a : Fin d → ℝ), 0 < d → (∀ i, 0 ≤ a i) → Good a →
    ∀ (ν δ w : ℝ) (k : ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ) (F : ℝ → ℂ),
    0 < δ → 0 < w → (∀ i, δ ≤ |f i - ν|) →
    (∀ s : ℝ, 0 ≤ s → s < 1 → Summable (weight (fun i => f i - ν) c s)) →
    Tendsto (fun u => ‖F u - spectrum ν (((k : ℝ) * w : ℝ) : ℂ) c f u‖) atTop (𝓝 0) →
    ∀ (m : ℕ → ℕ) (t : ℕ → ℝ), Tendsto m atTop atTop → Tendsto t atTop atTop →
      ∀ᶠ n in atTop, round ((read a (m n) ν F (t n)).re / w) = (k : ℤ)
```

</details>

## 7. [`Proof.count`](../../projects/frequency-recovery/Proof.lean#L81)

```lean
Questions.Count
```

Local references include [`Questions.Count`](../../projects/frequency-recovery/Questions.lean#L121).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Count : Prop :=
  ∀ (m r : ℕ) (c f : ℕ → ℝ) (F : ℝ → ℂ) (b ν w X : ℝ) (I : Finset ℕ),
    0 < m → Summable c → (∀ i, 0 ≤ c i) → F = positive_sum c f →
    0 < X → X ≤ π → (∀ i ∈ I, w ≤ c i) →
    (∀ i ∈ I, (m : ℝ) * |π * ((f i - ν) * b)| ≤ X) →
    (I.card : ℝ) * (w * sinc X ^ (2*r)) ≤ two_sided m r b ν F
```

</details>

## 8. [`Proof.find`](../../projects/frequency-recovery/Proof.lean#L86)

```lean
Questions.Find
```

Local references include [`Questions.Find`](../../projects/frequency-recovery/Questions.lean#L130).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Find : Prop :=
  ∀ (m r : ℕ) (c f : ℕ → ℝ) (F : ℝ → ℂ) (b ν h D Y : ℝ),
    0 < m → Summable c → (∀ i, 0 ≤ c i) → F = positive_sum c f →
    0 < Y → Y ≤ π / 2 →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (F 0).re - (F (h*t)).re ≤ D) →
    (∀ i, π / 2 < |π * ((f i - ν) * b)| → 2 ≤ |2 * π * (f i * h)|) →
    (1 / ((m : ℝ) * sin Y)) ^ (2*r) * (F 0).re + 2 * D < two_sided m r b ν F →
    ∃ i, |π * ((f i - ν) * b)| < Y
```

</details>
