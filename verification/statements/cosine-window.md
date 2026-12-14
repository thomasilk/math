# Statements in cosine-window

[Project](../../projects/cosine-window/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 6 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.paper`](../../projects/cosine-window/Proof.lean#L26)

```lean
Questions.paperScore
```

Local references include [`Questions.paperScore`](../../projects/cosine-window/Questions.lean#L32).

<details>
<summary>Read the definition in the question file</summary>

```lean
def paperScore : Prop :=
  ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ f : ℝ → ℝ, Continuous f →
    score w f ≤ score w (fun x => cos (√2*w*x)) ∧
    (score w f = score w (fun x => cos (√2*w*x)) →
      EqOn f (cosine (√2*w) (m f)) (Icc a b))
```

</details>

## 2. [`Proof.stability`](../../projects/cosine-window/Proof.lean#L34)

```lean
∀ (w k : ℝ), k ^ 2 = 2 * w ^ 2 → 0 < k → k < Real.pi → Questions.sharpStability w k
```

Local references include [`Questions.sharpStability`](../../projects/cosine-window/Questions.lean#L38).

<details>
<summary>Read the definition in the question file</summary>

```lean
def sharpStability (w k : ℝ) : Prop :=
  (∀ f, Continuous f →
    (1 - k^2/π^2)*dev k f ≤ gap w k f ∧
    (left f = m f / 2 → (1 - k^2/(4*π^2))*dev k f ≤ gap w k f) ∧
    2*(k * cos (k*b) / sin (k*b))*(left f - m f/2)^2 ≤ gap w k f) ∧
  (∀ M, ∃ f, Continuous f ∧ m f = M ∧ 0 < dev k f ∧
    gap w k f = (1 - k^2/π^2)*dev k f) ∧
  (∀ M, ∃ f, Continuous f ∧ m f = M ∧ left f = M/2 ∧ 0 < dev k f ∧
    gap w k f = (1 - k^2/(4*π^2))*dev k f)
```

</details>

## 3. [`Proof.nonnegative`](../../projects/cosine-window/Proof.lean#L55)

```lean
∀ (w k M : ℝ),
  k ^ 2 = 2 * w ^ 2 →
    0 < k → 0 < M → (k < Real.pi → Questions.low w k M) ∧ (Real.pi ≤ k → Questions.high w k M)
```

Local references include [`Questions.low`](../../projects/cosine-window/Questions.lean#L48), [`Questions.high`](../../projects/cosine-window/Questions.lean#L53).

## 4. [`Proof.at_transition`](../../projects/cosine-window/Proof.lean#L75)

```lean
∀ (w : ℝ), Real.pi ^ 2 = 2 * w ^ 2 → Questions.critical w
```

Local references include [`Questions.critical`](../../projects/cosine-window/Questions.lean#L59).

<details>
<summary>Read the definition in the question file</summary>

```lean
def critical (w : ℝ) : Prop :=
  ∀ f, Continuous f → π^2*(m f)^2/4 ≤ Q w f ∧
    (Q w f = π^2*(m f)^2/4 ↔
      ∃ t : ℝ, EqOn f (fun x => cosine π (m f) x + t*π*cos (π*(x-a))) (Icc a b))
```

</details>

## 5. [`Proof.above_transition`](../../projects/cosine-window/Proof.lean#L80)

```lean
∀ (w k : ℝ), k ^ 2 = 2 * w ^ 2 → Real.pi < k → Questions.noLowerBound w
```

Local references include [`Questions.noLowerBound`](../../projects/cosine-window/Questions.lean#L64).

<details>
<summary>Read the definition in the question file</summary>

```lean
def noLowerBound (w : ℝ) : Prop :=
  ∀ M B, ∃ f, Continuous f ∧ m f = M ∧ Q w f < B
```

</details>

## 6. [`MathLab.Window.cost_cut`](../../projects/cosine-window/MathLab/WindowStability.lean#L74)

```lean
∀ {f : ℝ → ℝ} {w k c : ℝ},
  Continuous f →
    k ^ 2 = 2 * w ^ 2 →
      0 < k →
        k < Real.pi →
          MathLab.Window.lo < c →
            c < MathLab.Window.hi →
              MathLab.Window.minimumCost w k * MathLab.Window.mass f ^ 2 +
                  (MathLab.Window.bend k (c - MathLab.Window.lo) +
                      MathLab.Window.bend k (MathLab.Window.hi - c)) *
                    (MathLab.Window.centered f c -
                        MathLab.Window.ideal k (MathLab.Window.mass f) c) ^
                      2 ≤
                MathLab.Window.cost w f
```

Local references include [`MathLab.Window.bend`](../../projects/cosine-window/MathLab/PinnedArc.lean#L17), [`MathLab.Window.lo`](../../projects/cosine-window/MathLab/WindowEnergy.lean#L15), [`MathLab.Window.hi`](../../projects/cosine-window/MathLab/WindowEnergy.lean#L16), [`MathLab.Window.mass`](../../projects/cosine-window/MathLab/WindowEnergy.lean#L20), [`MathLab.Window.centered`](../../projects/cosine-window/MathLab/WindowEnergy.lean#L21), [`MathLab.Window.cost`](../../projects/cosine-window/MathLab/WindowEnergy.lean#L23), [`MathLab.Window.minimumCost`](../../projects/cosine-window/MathLab/WindowEnergy.lean#L26), [`MathLab.Window.ideal`](../../projects/cosine-window/MathLab/WindowEnergy.lean#L28).
