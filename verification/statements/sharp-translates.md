# Statements in sharp-translates

[Project](../../projects/sharp-translates/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 22 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.equation`](../../projects/sharp-translates/Proof.lean#L8)

```lean
Questions.Equation
```

Local references include [`Questions.Equation`](../../projects/sharp-translates/Questions.lean#L112).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Equation : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m →
    let r := rate a c m
    0 < r ∧ r ≤ 1 ∧ r*a ≤ c ∧ r*(1-r)*(m-a^2) = (c-r*a)^2
```

</details>

## 2. [`Proof.by_count`](../../projects/sharp-translates/Proof.lean#L11)

```lean
Questions.FixedCount
```

Local references include [`Questions.FixedCount`](../../projects/sharp-translates/Questions.lean#L117).

<details>
<summary>Read the definition in the question file</summary>

```lean
def FixedCount : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ t : ℕ,
    Success a c m (fun _ _ u => u ≤ t) (fun D n => count (rate a c m) c D n t)
```

</details>

## 3. [`Proof.count_sharp`](../../projects/sharp-translates/Proof.lean#L15)

```lean
Questions.FixedSharp
```

Local references include [`Questions.FixedSharp`](../../projects/sharp-translates/Questions.lean#L121).

<details>
<summary>Read the definition in the question file</summary>

```lean
def FixedSharp : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m →
    ∀ (p : ℚ) (t : ℕ) (w : ℝ), 0 < (p:ℝ) → a*p ≤ 1 →
      count (rate a c m) c 1 p t < w → CountFailure a c m p t w
```

</details>

## 4. [`Proof.any_budget`](../../projects/sharp-translates/Proof.lean#L18)

```lean
Questions.EveryBudget
```

Local references include [`Questions.EveryBudget`](../../projects/sharp-translates/Questions.lean#L126).

<details>
<summary>Read the definition in the question file</summary>

```lean
def EveryBudget : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ L w : ℝ, 0 ≤ L →
    payable a c (rate a c m) L w → ByPrice a c m L w
```

</details>

## 5. [`Proof.any_sharp`](../../projects/sharp-translates/Proof.lean#L22)

```lean
Questions.EverySharp
```

Local references include [`Questions.EverySharp`](../../projects/sharp-translates/Questions.lean#L130).

<details>
<summary>Read the definition in the question file</summary>

```lean
def EverySharp : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ L w : ℝ, 0 ≤ L →
    ¬payable a c (rate a c m) L w → PriceFailure a c m L w
```

</details>

## 6. [`Proof.long_budget`](../../projects/sharp-translates/Proof.lean#L25)

```lean
Questions.ContinuousBound
```

Local references include [`Questions.ContinuousBound`](../../projects/sharp-translates/Questions.lean#L134).

<details>
<summary>Read the definition in the question file</summary>

```lean
def ContinuousBound : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ L : ℝ,
    let r := rate a c m
    1 ≤ L*a → 2 ≤ L*c/r → ByPrice a c m L (r*(1-exp (-(L*c/r))))
```

</details>

## 7. [`Proof.price_sharp`](../../projects/sharp-translates/Proof.lean#L31)

```lean
Questions.ContinuousSharp
```

Local references include [`Questions.ContinuousSharp`](../../projects/sharp-translates/Questions.lean#L139).

<details>
<summary>Read the definition in the question file</summary>

```lean
def ContinuousSharp : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ L w : ℝ, 0 ≤ L →
    let r := rate a c m
    r*(1-exp (-(L*c/r))) < w → PriceFailure a c m L w
```

</details>

## 8. [`Proof.cutoff`](../../projects/sharp-translates/Proof.lean#L34)

```lean
Questions.Threshold
```

Local references include [`Questions.Threshold`](../../projects/sharp-translates/Questions.lean#L144).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Threshold : Prop :=
  ∀ a c m : ℝ, 0 < c → c ≤ a → a ≤ 1 → a^2 ≤ m → ∀ L : ℝ, 0 < L →
    let r := rate a c m
    (¬PriceFailure a c m L (r*(1-exp (-(L*c/r))))) ↔ 1 ≤ L*a ∧ 2 ≤ L*c/r
```

</details>

## 9. [`Proof.original_bounds`](../../projects/sharp-translates/Proof.lean#L37)

```lean
Questions.Unrounded
```

Local references include [`Questions.Unrounded`](../../projects/sharp-translates/Questions.lean#L149).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Unrounded : Prop :=
  ∀ b L : ℝ, 2 ≤ b → 2 ≤ L →
    ByPrice (aB b) (cB b) (mB b) L (1-gap b L)
```

</details>

## 10. [`Proof.original_sharp`](../../projects/sharp-translates/Proof.lean#L46)

```lean
Questions.UnroundedSharp
```

Local references include [`Questions.UnroundedSharp`](../../projects/sharp-translates/Questions.lean#L153).

<details>
<summary>Read the definition in the question file</summary>

```lean
def UnroundedSharp : Prop :=
  ∀ b L K : ℝ, 2 ≤ b → 0 ≤ L → K < gap b L →
    PriceFailure (aB b) (cB b) (mB b) L (1-K)
```

</details>

## 11. [`Proof.simple`](../../projects/sharp-translates/Proof.lean#L49)

```lean
Questions.Simple
```

Local references include [`Questions.Simple`](../../projects/sharp-translates/Questions.lean#L157).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Simple : Prop :=
  ∀ b L : ℝ, 2 ≤ b → 2 ≤ L →
    ByPrice (aB b) (cB b) (mB b) L (1-19/b^4-exp (-L))
```

</details>

## 12. [`Proof.double_bound`](../../projects/sharp-translates/Proof.lean#L58)

```lean
Questions.Double
```

Local references include [`Questions.Double`](../../projects/sharp-translates/Questions.lean#L161).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Double : Prop :=
  ∀ b : ℝ, 2 ≤ b →
    ByPrice (aB b) (cB b) (mB b) (2*log (1+2*b^2)) (1-77/(4*b^4))
```

</details>

## 13. [`Proof.bracket`](../../projects/sharp-translates/Proof.lean#L67)

```lean
Questions.Bracket
```

Local references include [`Questions.Bracket`](../../projects/sharp-translates/Questions.lean#L165).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Bracket : Prop :=
  ∀ b L : ℝ, 2 ≤ b → 0 < L →
    19-196*(b^4)⁻¹-84/L ≤ b^4*(gap b L-exp (-L)) ∧ b^4*(gap b L-exp (-L)) ≤ 19
```

</details>

## 14. [`Proof.growing`](../../projects/sharp-translates/Proof.lean#L70)

```lean
Questions.Growing
```

Local references include [`Questions.Growing`](../../projects/sharp-translates/Questions.lean#L169).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Growing : Prop :=
  ∀ L : ℝ → ℝ, Tendsto L atTop atTop →
    Tendsto (fun b => b^4*(gap b (L b)-exp (-(L b)))) atTop (𝓝 19)
```

</details>

## 15. [`Proof.single_limit`](../../projects/sharp-translates/Proof.lean#L73)

```lean
Questions.SingleLimit
```

Local references include [`Questions.SingleLimit`](../../projects/sharp-translates/Questions.lean#L173).

<details>
<summary>Read the definition in the question file</summary>

```lean
def SingleLimit : Prop :=
  Tendsto (fun b => b^4*(gap b (log (1+2*b^2))-1/(2*b^2))) atTop (𝓝 (75/4))
```

</details>

## 16. [`Proof.double_limit`](../../projects/sharp-translates/Proof.lean#L76)

```lean
Questions.DoubleLimit
```

Local references include [`Questions.DoubleLimit`](../../projects/sharp-translates/Questions.lean#L176).

<details>
<summary>Read the definition in the question file</summary>

```lean
def DoubleLimit : Prop :=
  Tendsto (fun b => b^4*gap b (2*log (1+2*b^2))) atTop (𝓝 (77/4))
```

</details>

## 17. [`Proof.single_sharp`](../../projects/sharp-translates/Proof.lean#L79)

```lean
Questions.SingleLimitSharp
```

Local references include [`Questions.SingleLimitSharp`](../../projects/sharp-translates/Questions.lean#L179).

<details>
<summary>Read the definition in the question file</summary>

```lean
def SingleLimitSharp : Prop :=
  ∀ K : ℝ, K < 75/4 → ∀ᶠ b : ℝ in atTop,
    PriceFailure (aB b) (cB b) (mB b) (log (1+2*b^2)) (1-(1/(2*b^2)+K/b^4))
```

</details>

## 18. [`Proof.double_sharp`](../../projects/sharp-translates/Proof.lean#L82)

```lean
Questions.DoubleLimitSharp
```

Local references include [`Questions.DoubleLimitSharp`](../../projects/sharp-translates/Questions.lean#L183).

<details>
<summary>Read the definition in the question file</summary>

```lean
def DoubleLimitSharp : Prop :=
  ∀ K : ℝ, K < 77/4 → ∀ᶠ b : ℝ in atTop,
    PriceFailure (aB b) (cB b) (mB b) (2*log (1+2*b^2)) (1-K/b^4)
```

</details>

## 19. [`Proof.finite_test_exact`](../../projects/sharp-translates/Proof.lean#L85)

```lean
Questions.Finite
```

Local references include [`Questions.Finite`](../../projects/sharp-translates/Questions.lean#L194).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Finite : Prop :=
  ∀ a c r L w : ℝ, 0 < r → 1 ≤ L*a → 1 ≤ L*c/r → L*c/r < 2 →
    (payable a c r L w ↔
      ∀ t : ℕ, 1 ≤ t → t ≤ endIndex (L*c/r) → w ≤ entry r c L t)
```

</details>

## 20. [`Proof.locate`](../../projects/sharp-translates/Proof.lean#L88)

```lean
Questions.Locate
```

Local references include [`Questions.Locate`](../../projects/sharp-translates/Questions.lean#L199).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Locate : Prop :=
  ∀ r c L : ℝ, 0 < r → 1 ≤ L*c/r → L*c/r < 2 →
    ∃ t : ℕ, t ≤ endIndex (L*c/r) ∧ minimumAt r c L t ∧
      ∀ i : ℕ, 1 ≤ i → (entry r c L i ≤ entry r c L (i+1) ↔ t ≤ i)
```

</details>

## 21. [`Proof.neighbors`](../../projects/sharp-translates/Proof.lean#L94)

```lean
Questions.Neighbors
```

Local references include [`Questions.Neighbors`](../../projects/sharp-translates/Questions.lean#L204).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Neighbors : Prop :=
  ∀ a c r L w : ℝ, 0 < r → 1 ≤ L*a → 1 ≤ L*c/r → L*c/r < 2 →
    ∀ t : ℕ, minimumAt r c L t → (payable a c r L w ↔ w ≤ entry r c L t)
```

</details>

## 22. [`Proof.half`](../../projects/sharp-translates/Proof.lean#L97)

```lean
Questions.Half
```

Local references include [`Questions.Half`](../../projects/sharp-translates/Questions.lean#L208).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Half : Prop :=
  ∀ a c r L w : ℝ, 0 < r → 1 ≤ L*a → 1 ≤ L*c/r →
    (minimumAt r c L 1 ↔ L*c/r ≤ 3/2) ∧
    (L*c/r ≤ 3/2 → (payable a c r L w ↔ w ≤ L*c/2))
```

</details>
