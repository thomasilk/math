# Statements in finite-spectra

[Project](../../projects/finite-spectra/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 20 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.finite_lists`](../../projects/finite-spectra/Proof.lean#L31)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E), Questions.FiniteLists T ξ x
```

Local references include [`Questions.FiniteLists`](../../projects/finite-spectra/Questions.lean#L69).

<details>
<summary>Read the definition in the question file</summary>

```lean
def FiniteLists : Prop :=
  spectralRadius ℂ T = 0 →
  ((spectrum ℂ (change T ξ x)).Finite ↔ ∃ L : Multiset ℂ, 0 ∉ L ∧ lists (change T ξ x) L) ∧
  ((spectrum ℂ (change T ξ x)).Finite ↔ ∃ y, starts T ξ x y)
```

</details>

## 2. [`Proof.rank_one_test`](../../projects/finite-spectra/Proof.lean#L36)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E), Questions.RankOneTest T
```

Local references include [`Questions.RankOneTest`](../../projects/finite-spectra/Questions.lean#L74).

<details>
<summary>Read the definition in the question file</summary>

```lean
def RankOneTest (T : E →L[ℂ] E) : Prop :=
  spectralRadius ℂ T = 0 → ¬FiniteDimensional ℂ E →
    ((∃ F : E →L[ℂ] E, rankOne F ∧ (spectrum ℂ (T+F)).Finite) ↔
      ∃ F : E →L[ℂ] E, rankOne F ∧ spectralRadius ℂ (T+F) = 0)
```

</details>

## 3. [`Proof.same_measurement`](../../projects/finite-spectra/Proof.lean#L40)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ), Questions.SameMeasurement T ξ
```

Local references include [`Questions.SameMeasurement`](../../projects/finite-spectra/Questions.lean#L79).

<details>
<summary>Read the definition in the question file</summary>

```lean
def SameMeasurement : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T →
    ((∃ x, x ≠ 0 ∧ (spectrum ℂ (change T ξ x)).Finite) ↔
      ∃ y, y ≠ 0 ∧ spectralRadius ℂ (change T ξ y) = 0)
```

</details>

## 4. [`Proof.family_rule`](../../projects/finite-spectra/Proof.lean#L44)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x y v : E), Questions.FamilyRule T ξ x y v
```

Local references include [`Questions.FamilyRule`](../../projects/finite-spectra/Questions.lean#L84).

<details>
<summary>Read the definition in the question file</summary>

```lean
def FamilyRule : Prop :=
  starts T ξ x y →
    (family T ξ x v ↔ starts T ξ v y)
```

</details>

## 5. [`Proof.readings`](../../projects/finite-spectra/Proof.lean#L48)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x y : E) (L : Multiset ℂ), Questions.Readings T ξ x y L
```

Local references include [`Questions.Readings`](../../projects/finite-spectra/Questions.lean#L88).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Readings : Prop :=
  spectralRadius ℂ T = 0 → starts T ξ x y → 0 ∉ L →
    (lists (change T ξ x) L ↔
      ∀ j : ℕ, ξ (((change T ξ y)^j) (x-y)) = -(P L).coeff (j+1)) ∧
    (lists (change T ξ x) L → ∀ z, D T ξ x z = D T ξ y z * (P L).eval z)
```

</details>

## 6. [`Proof.replacement`](../../projects/finite-spectra/Proof.lean#L55)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E) (L M : Multiset ℂ), Questions.Replacement T ξ x L M
```

Local references include [`Questions.Replacement`](../../projects/finite-spectra/Questions.lean#L95).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Replacement : Prop :=
  spectralRadius ℂ T = 0 → 0 ∉ L → lists (change T ξ x) L → 0 ∉ M →
    ((∃ v, family T ξ x v ∧ lists (change T ξ v) M) ↔
      visible (change T ξ x) ξ (M.card - L.card))
```

</details>

## 7. [`Proof.shorter`](../../projects/finite-spectra/Proof.lean#L59)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E) (L M : Multiset ℂ), Questions.Shorter T ξ x L M
```

Local references include [`Questions.Shorter`](../../projects/finite-spectra/Questions.lean#L100).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Shorter : Prop :=
  spectralRadius ℂ T = 0 → 0 ∉ L → lists (change T ξ x) L → 0 ∉ M → M.card ≤ L.card →
    ∃ v, family T ξ x v ∧ lists (change T ξ v) M
```

</details>

## 8. [`Proof.all_choices`](../../projects/finite-spectra/Proof.lean#L63)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x v : E) (M : Multiset ℂ), Questions.AllChoices T ξ x v M
```

Local references include [`Questions.AllChoices`](../../projects/finite-spectra/Questions.lean#L104).

<details>
<summary>Read the definition in the question file</summary>

```lean
def AllChoices : Prop :=
  spectralRadius ℂ T = 0 → 0 ∉ M → family T ξ x v → lists (change T ξ v) M →
    ∀ w, (family T ξ x w ∧ lists (change T ξ w) M) ↔
      dies T (w-v) ∧ ∀ j : ℕ, ξ ((T^j) (w-v)) = 0
```

</details>

## 9. [`Proof.trace_difference`](../../projects/finite-spectra/Proof.lean#L67)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x v : E) (L M : Multiset ℂ), Questions.Trace T ξ x v L M
```

Local references include [`Questions.Trace`](../../projects/finite-spectra/Questions.lean#L109).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Trace : Prop :=
  spectralRadius ℂ T = 0 → 0 ∉ L → lists (change T ξ x) L →
    0 ∉ M → lists (change T ξ v) M → family T ξ x v → ξ v - ξ x = M.sum - L.sum
```

</details>

## 10. [`Proof.unique_start`](../../projects/finite-spectra/Proof.lean#L71)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E), Questions.UniqueStart T ξ x
```

Local references include [`Questions.UniqueStart`](../../projects/finite-spectra/Questions.lean#L114).

<details>
<summary>Read the definition in the question file</summary>

```lean
def UniqueStart : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T →
    ((spectrum ℂ (change T ξ x)).Finite ↔ ∃! y, starts T ξ x y)
```

</details>

## 11. [`Proof.unique_choice`](../../projects/finite-spectra/Proof.lean#L75)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E) (L M : Multiset ℂ), Questions.UniqueChoice T ξ x L M
```

Local references include [`Questions.UniqueChoice`](../../projects/finite-spectra/Questions.lean#L118).

<details>
<summary>Read the definition in the question file</summary>

```lean
def UniqueChoice : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T →
    0 ∉ L → lists (change T ξ x) L → 0 ∉ M →
    ((∃ v, family T ξ x v ∧ lists (change T ξ v) M) ↔ grows (change T ξ x) (M.card - L.card)) ∧
    ((∃! v, family T ξ x v ∧ lists (change T ξ v) M) ↔ grows (change T ξ x) (M.card - L.card))
```

</details>

## 12. [`Proof.accounting`](../../projects/finite-spectra/Proof.lean#L81)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x y : E) (L : Multiset ℂ), Questions.Accounting T ξ x y L
```

Local references include [`Questions.Accounting`](../../projects/finite-spectra/Questions.lean#L124).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Accounting : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T → starts T ξ x y →
    0 ∉ L → lists (change T ξ x) L → ∀ n : ℕ,
    (((change T ξ y)^n) (x-y) = 0 ↔ L.card ≤ n) ∧
    FiniteDimensional ℂ (level (change T ξ y) (n+L.card)) ∧
    FiniteDimensional ℂ (level (change T ξ x) n) ∧
    Module.finrank ℂ (level (change T ξ y) (n+L.card)) =
      Module.finrank ℂ (level (change T ξ x) n) + L.card
```

</details>

## 13. [`Proof.square_zero`](../../projects/finite-spectra/Proof.lean#L86)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E) (L M : Multiset ℂ), Questions.SquareZero T ξ x L M
```

Local references include [`Questions.SquareZero`](../../projects/finite-spectra/Questions.lean#L133).

<details>
<summary>Read the definition in the question file</summary>

```lean
def SquareZero : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T → x ≠ 0 → ξ ≠ 0 →
    0 ∉ L → lists (change T ξ x) L → 0 ∉ M →
    ((∃ v, family T ξ x v ∧ lists (change T ξ v) M ∧
      rankOne (ξ.smulRight v) ∧ (ξ.smulRight v)^2 = 0) ↔
      grows (change T ξ x) (M.card - L.card) ∧ M.sum = L.sum - ξ x)
```

</details>

## 14. [`Proof.orbit`](../../projects/finite-spectra/Proof.lean#L90)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x y : E) (L : Multiset ℂ), Questions.Orbit T ξ x y L
```

Local references include [`Questions.Orbit`](../../projects/finite-spectra/Questions.lean#L140).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Orbit : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T → starts T ξ x y →
    0 ∉ L → lists (change T ξ x) L → ∀ V : Submodule ℂ E, IsClosed (V : Set E) → keeps T V →
    (x ∈ V ↔ y ∈ V ∧ level (change T ξ y) L.card ≤ V)
```

</details>

## 15. [`Proof.preservation`](../../projects/finite-spectra/Proof.lean#L94)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x v : E) (L M : Multiset ℂ),
  Questions.Preservation T ξ x v L M
```

Local references include [`Questions.Preservation`](../../projects/finite-spectra/Questions.lean#L145).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Preservation : Prop :=
  spectralRadius ℂ T = 0 → Function.Injective T →
    0 ∉ L → lists (change T ξ x) L → 0 ∉ M → lists (change T ξ v) M →
    family T ξ x v → ∀ V : Submodule ℂ E, IsClosed (V : Set E) → keeps T V →
    (M.card ≤ L.card → keeps (change T ξ x) V → keeps (change T ξ v) V) ∧
    (M.card = L.card → (keeps (change T ξ x) V ↔ keeps (change T ξ v) V))
```

</details>

## 16. [`Proof.exponential`](../../projects/finite-spectra/Proof.lean#L100)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E) (L : Multiset ℂ) (m : ℕ),
  Questions.Exponential T ξ x L m
```

Local references include [`Questions.Exponential`](../../projects/finite-spectra/Questions.lean#L153).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Exponential (m : ℕ) : Prop :=
  0 < m → tau T m ≠ ⊤ → 0 ∉ L → lists (change T ξ x) L →
    (∀ j < m-1, gap T ξ x L j = 0) →
    (∀ z, D T ξ x z = (P L).eval z * Complex.exp (-gap T ξ x L (m-1) * z^m)) ∧
      Real.exp 1 * ‖gap T ξ x L (m-1)‖ ≤ (tau T m).toReal
```

</details>

## 17. [`Proof.common`](../../projects/finite-spectra/Proof.lean#L107)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E) (L : Multiset ℂ) (m : ℕ), Questions.Common T ξ x L m
```

Local references include [`Questions.Common`](../../projects/finite-spectra/Questions.lean#L162).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Common (m : ℕ) : Prop :=
  0 < m → tau T m = 0 → Function.Injective T → x ≠ 0 → ξ ≠ 0 →
    0 ∉ L → lists (change T ξ x) L → (∀ j < m-1, gap T ξ x L j = 0) → shared T ξ
```

</details>

## 18. [`Proof.trace_test`](../../projects/finite-spectra/Proof.lean#L114)

```lean
∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] [CompleteSpace E]
  (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x : E) (L : Multiset ℂ), Questions.TraceTest T ξ x L
```

Local references include [`Questions.TraceTest`](../../projects/finite-spectra/Questions.lean#L166).

<details>
<summary>Read the definition in the question file</summary>

```lean
def TraceTest : Prop :=
  tau T 2 = 0 → Function.Injective T → x ≠ 0 → ξ ≠ 0 →
    0 ∉ L → lists (change T ξ x) L → ξ x = L.sum → shared T ξ
```

</details>

## 19. [`Proof.all_sizes`](../../projects/finite-spectra/Proof.lean#L118)

```lean
Questions.AllSizes
```

Local references include [`Questions.AllSizes`](../../projects/finite-spectra/Questions.lean#L176).

<details>
<summary>Read the definition in the question file</summary>

```lean
def AllSizes : Prop :=
  ∃ (A : Pair →L[ℂ] Pair) (f : Pair →L[ℂ] ℂ), spectralRadius ℂ A = 0 ∧
    Function.Injective A ∧ f ≠ 0 ∧
    (∀ k : ℕ, ∃ y, spectralRadius ℂ (change A f y) = 0 ∧
      ∀ L : Multiset ℂ, 0 ∉ L → ((∃ v, starts A f v y ∧ lists (change A f v) L) ↔ L.card ≤ k)) ∧
    (∃ y, spectralRadius ℂ (change A f y) = 0 ∧
      ∀ L : Multiset ℂ, 0 ∉ L → ∃! v, starts A f v y ∧ lists (change A f v) L)
```

</details>

## 20. [`Proof.boundary`](../../projects/finite-spectra/Proof.lean#L132)

```lean
∀ (m k : ℕ), Questions.Boundary m k
```

Local references include [`Questions.Boundary`](../../projects/finite-spectra/Questions.lean#L196).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Boundary (m k : ℕ) : Prop :=
  0 < m → ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℂ B)
    (_ : CompleteSpace B) (A : B →L[ℂ] B) (f : B →L[ℂ] ℂ) (u : B), fullExample m k A f u
```

</details>
