# Statements in few-translates

[Project](../../projects/few-translates/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 7 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.residual`](../../projects/few-translates/Proof.lean#L16)

```lean
Questions.Residual
```

Local references include [`Questions.Residual`](../../projects/few-translates/Questions.lean#L28).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Residual : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (p : ι → ℝ) (X : ι → Module.End ℂ E),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, (1-X i).IsPositive) →
    ∀ (V : Submodule ℂ E) (t : ℕ),
      missed p X V t ≤ tr (V.starProjection.toLinearMap * (1-mean p X)^t)
```

</details>

## 2. [`Proof.coverage`](../../projects/few-translates/Proof.lean#L21)

```lean
Questions.Coverage
```

Local references include [`Questions.Coverage`](../../projects/few-translates/Questions.lean#L35).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Coverage : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (p : ι → ℝ) (X : ι → Module.End ℂ E),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, (X i).IsPositive) →
    (∀ i, (1-X i).IsPositive) → 0 < tr (mean p X) → 0 < tr ((mean p X)^2) →
    ∀ t : ℕ, let a := tr (mean p X)
             let b := tr ((mean p X)^2)
             a^2/b * (1 - (1-b/a)^t) ≤ (finrank ℂ E : ℝ) - missed p X ⊤ t
```

</details>

## 3. [`Proof.selection`](../../projects/few-translates/Proof.lean#L26)

```lean
Questions.Selection
```

Local references include [`Questions.Selection`](../../projects/few-translates/Questions.lean#L44).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Selection : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] (p : ι → ℝ) (X : ι → Module.End ℂ E),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, (X i).IsPositive) →
    (∀ i, (1-X i).IsPositive) → 0 < tr (mean p X) → 0 < tr ((mean p X)^2) →
    ∀ t : ℕ, let a := tr (mean p X)
             let b := tr ((mean p X)^2)
             ∃ s : Finset ι, s.card ≤ t ∧
               a^2/b * (1 - (1-b/a)^t) ≤ (finrank ℂ ↥(⨆ i ∈ s, LinearMap.range (X i)) : ℝ)
```

</details>

## 4. [`Proof.translations`](../../projects/few-translates/Proof.lean#L30)

```lean
Questions.Translations
```

Local references include [`Questions.Translations`](../../projects/few-translates/Questions.lean#L65).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Translations : Prop :=
  ∀ (S T Γ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    [Group Γ] [Fintype Γ] (ρ : Γ →* Module.End ℂ T) (P : Module.End ℂ T) (B : S →ₗ[ℂ] T),
    (∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) →
    P.IsSymmetricProjection → (∀ s, Commute P (ρ s)) →
    ∀ (D ε : ℝ) (t : ℕ), 0 < D → 0 < (finrank ℂ S : ℝ) → 0 ≤ ε → 3 * ε ≤ 1 →
    near (P ∘ₗ B) ε →
    D * (∑ s : Γ, hs2 (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*((1+ε)*(finrank ℂ S : ℝ)^2) →
    ∃ s : Finset Γ, s.card ≤ t ∧
      (1-3*ε)*(1-(1-min 1 ((finrank ℂ S : ℝ)/D))^t)*D ≤
        (finrank ℂ ↥(⨆ i ∈ s, LinearMap.range (P ∘ₗ ρ i ∘ₗ B)) : ℝ)
```

</details>

## 5. [`Proof.fill`](../../projects/few-translates/Proof.lean#L34)

```lean
Questions.Fill
```

Local references include [`Questions.Fill`](../../projects/few-translates/Questions.lean#L79).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Fill : Prop :=
  ∀ (S T Γ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    [Group Γ] [Fintype Γ] (ρ : Γ →* Module.End ℂ T) (P : Module.End ℂ T) (B : S →ₗ[ℂ] T),
    (∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x,y⟫_ℂ) →
    P.IsSymmetricProjection → (∀ s, Commute P (ρ s)) →
    ∀ (b : ℝ) (R : Submodule ℂ S), 2 ≤ b → 0 < (finrank ℂ (LinearMap.range P) : ℝ) →
    0 < (finrank ℂ S : ℝ) → (finrank ℂ S : ℝ) - finrank ℂ R ≤ (b^8)⁻¹ * finrank ℂ S →
    near (P ∘ₗ B) (8*b^2)⁻¹ →
    (finrank ℂ (LinearMap.range P) : ℝ) * (∑ s : Γ, hs2 (B.adjoint ∘ₗ ρ s ∘ₗ B)) ≤
      (Fintype.card Γ : ℝ)*((1+(8*b^2)⁻¹)*(finrank ℂ S : ℝ)^2) →
    ∃ s : Finset Γ,
      (s.card : ℝ) * finrank ℂ S ≤ finrank ℂ (LinearMap.range P) * Real.log (1+2*b^2) ∧
      (1 - 7/(8*b^2)) * finrank ℂ (LinearMap.range P) ≤
        (finrank ℂ ↥(⨆ i ∈ s, R.map (P ∘ₗ ρ i ∘ₗ B)) : ℝ)
```

</details>

## 6. [`Proof.optimal_loss`](../../projects/few-translates/Proof.lean#L38)

```lean
Questions.OptimalLoss
```

Local references include [`Questions.OptimalLoss`](../../projects/few-translates/Questions.lean#L115).

<details>
<summary>Read the definition in the question file</summary>

```lean
def OptimalLoss : Prop :=
  ∀ K : ℝ, K < 7/8 → ∀ᶠ N in atTop, Counter N 1 K
```

</details>

## 7. [`Proof.optimal_budget`](../../projects/few-translates/Proof.lean#L41)

```lean
Questions.OptimalBudget
```

Local references include [`Questions.OptimalBudget`](../../projects/few-translates/Questions.lean#L118).

<details>
<summary>Read the definition in the question file</summary>

```lean
def OptimalBudget : Prop :=
  ∀ C K : ℝ, C < 1 → ∀ᶠ N in atTop, Counter N C K
```

</details>
