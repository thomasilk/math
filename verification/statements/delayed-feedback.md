# Statements in delayed-feedback

[Project](../../projects/delayed-feedback/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 15 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.binary_test`](../../projects/delayed-feedback/Proof.lean#L50)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] (T F : X →L[ℂ] X)
  (r : ℕ) (M : Submodule ℂ X),
  (∀ y ∈ M, Questions.binaryWords T F M r y) ↔ Questions.allBlocks T F r M
```

Local references include [`Questions.allBlocks`](../../projects/delayed-feedback/Questions.lean#L54), [`Questions.binaryWords`](../../projects/delayed-feedback/Questions.lean#L58).

## 2. [`Proof.moment_rule`](../../projects/delayed-feedback/Proof.lean#L58)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] (T : X →L[ℂ] X)
  (x : X) (ξ : X →L[ℂ] ℂ) (m r : ℕ), Questions.MomentRule T x ξ m r
```

Local references include [`Questions.MomentRule`](../../projects/delayed-feedback/Questions.lean#L105).

<details>
<summary>Read the definition in the question file</summary>

```lean
def MomentRule (T : X →L[ℂ] X) (x : X) (ξ : X →L[ℂ] ℂ) (m r : ℕ) : Prop :=
  0 < m → 0 < r → (∀ i : ℕ, ξ ((T^i) x) ≠ 0 ↔ m ∣ i+1) →
    ∀ M : Submodule ℂ X, allBlocks T (ξ.smulRight x) r M ↔
      keeps (T^r) M ∧ (∀ y ∈ M, ∀ k j : ℕ, ξ ((T^k) y) ≠ 0 →
        r.gcd m ∣ k+j+1 → (T^j) x ∈ M)
```

</details>

## 3. [`Proof.lengths_from_moments`](../../projects/delayed-feedback/Proof.lean#L64)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] (T : X →L[ℂ] X)
  (x : X) (ξ : X →L[ℂ] ℂ) (m r : ℕ),
  0 < m →
    0 < r →
      x ≠ 0 →
        ξ ≠ 0 →
          (∀ (i : ℕ), ξ ((T ^ i) x) ≠ 0 ↔ m ∣ i + 1) →
            (Questions.sharesBlock T (ξ.smulRight x) r ↔
              Questions.shared T (ξ.smulRight x) ∨ 1 < r.gcd m)
```

Local references include [`Questions.shared`](../../projects/delayed-feedback/Questions.lean#L43), [`Questions.sharesBlock`](../../projects/delayed-feedback/Questions.lean#L62).

## 4. [`Proof.higher_powers`](../../projects/delayed-feedback/Proof.lean#L74)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T : X →L[ℂ] X) (m k : ℕ), m < k → Questions.tau T m ≠ ⊤ → Questions.tau T k = 0
```

Local references include [`Questions.tau`](../../projects/delayed-feedback/Questions.lean#L19).

<details>
<summary>Read the definition in the question file</summary>

```lean
def tau (T : X →L[ℂ] X) (m : ℕ) : ENNReal :=
  liminf (fun n : ℕ => ENNReal.ofReal ((n:ℝ) * ‖T^(m*n)‖ ^ (1 / (n:ℝ)))) atTop
```

</details>

## 5. [`Proof.rigidity`](../../projects/delayed-feedback/Proof.lean#L79)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T : X →L[ℂ] X) (m : ℕ), Questions.Rigidity T m
```

Local references include [`Questions.Rigidity`](../../projects/delayed-feedback/Questions.lean#L67).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Rigidity (T : X →L[ℂ] X) (m : ℕ) : Prop :=
  0 < m → tau T m ≠ ⊤ → spectralRadius ℂ T = 0 ∧
  ∀ (x : X) (ξ : X →L[ℂ] ℂ), (∀ j < m-1, ξ ((T^j) x) = 0) →
    let b := ξ ((T^(m-1)) x)
    (spectralRadius ℂ (T + ξ.smulRight x) = 0 ↔
      ∀ z, phi T x ξ z = 1 - Complex.exp (-b*z^m)) ∧
    (spectralRadius ℂ (T + ξ.smulRight x) = 0 →
      Real.exp 1 * ‖b‖ ≤ (tau T m).toReal ∧
      K T (ξ.smulRight x) = (if b = 0 then Set.univ else {0,1}) ∧
      (b ≠ 0 → ∀ i : ℕ, ξ ((T^i) x) ≠ 0 ↔ m ∣ i+1))
```

</details>

## 6. [`Proof.one_step`](../../projects/delayed-feedback/Proof.lean#L91)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T F : X →L[ℂ] X) (m : ℕ), Questions.OneStep T F m
```

Local references include [`Questions.OneStep`](../../projects/delayed-feedback/Questions.lean#L78).

<details>
<summary>Read the definition in the question file</summary>

```lean
def OneStep (T F : X →L[ℂ] X) (m : ℕ) : Prop :=
  0 < m → tau T m = 0 → rankOne F → delayed T F m →
    spectralRadius ℂ (T+F) = 0 →
    ∃ M : Submodule ℂ X, part M ∧ between F M ∧ ∀ a : ℂ, keeps (T+a • F) M
```

</details>

## 7. [`Proof.one_test`](../../projects/delayed-feedback/Proof.lean#L100)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T : X →L[ℂ] X) (m : ℕ), Questions.OneTest T m
```

Local references include [`Questions.OneTest`](../../projects/delayed-feedback/Questions.lean#L83).

<details>
<summary>Read the definition in the question file</summary>

```lean
def OneTest (T : X →L[ℂ] X) (m : ℕ) : Prop :=
  0 < m → tau T m = 0 →
    (hasPart T ↔ ∃ F : X →L[ℂ] X, rankOne F ∧ delayed T F m ∧ spectralRadius ℂ (T+F) = 0)
```

</details>

## 8. [`Proof.square_test`](../../projects/delayed-feedback/Proof.lean#L107)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T : X →L[ℂ] X), Questions.SquareTest T
```

Local references include [`Questions.SquareTest`](../../projects/delayed-feedback/Questions.lean#L87).

<details>
<summary>Read the definition in the question file</summary>

```lean
def SquareTest (T : X →L[ℂ] X) : Prop :=
  tau T 2 = 0 →
    (hasPart T ↔ ∃ F : X →L[ℂ] X, rankOne F ∧ F^2 = 0 ∧ spectralRadius ℂ (T+F) = 0)
```

</details>

## 9. [`Proof.square_conclusion`](../../projects/delayed-feedback/Proof.lean#L113)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T F : X →L[ℂ] X), Questions.SquareConclusion T F
```

Local references include [`Questions.SquareConclusion`](../../projects/delayed-feedback/Questions.lean#L91).

<details>
<summary>Read the definition in the question file</summary>

```lean
def SquareConclusion (T F : X →L[ℂ] X) : Prop :=
  tau T 2 = 0 → rankOne F → F^2 = 0 → spectralRadius ℂ (T+F) = 0 →
    ∃ M : Submodule ℂ X, part M ∧ between F M ∧ ∀ a : ℂ, keeps (T+a • F) M
```

</details>

## 10. [`Proof.full_block`](../../projects/delayed-feedback/Proof.lean#L119)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T F : X →L[ℂ] X) (m : ℕ), Questions.FullBlock T F m
```

Local references include [`Questions.FullBlock`](../../projects/delayed-feedback/Questions.lean#L97).

<details>
<summary>Read the definition in the question file</summary>

```lean
def FullBlock (T F : X →L[ℂ] X) (m : ℕ) : Prop :=
  1 < m → tau T m ≠ ⊤ → rankOne F → delayed T F m → spectralRadius ℂ (T+F) = 0 →
    ∃ M : Submodule ℂ X, part M ∧ between F M ∧ keeps (T^m) M ∧ allBlocks T F m M
```

</details>

## 11. [`Proof.which_lengths`](../../projects/delayed-feedback/Proof.lean#L126)

```lean
∀ {X : Type u_1} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℂ X] [CompleteSpace X]
  (T F : X →L[ℂ] X) (m : ℕ), Questions.WhichLengths T F m
```

Local references include [`Questions.WhichLengths`](../../projects/delayed-feedback/Questions.lean#L101).

<details>
<summary>Read the definition in the question file</summary>

```lean
def WhichLengths (T F : X →L[ℂ] X) (m : ℕ) : Prop :=
  0 < m → tau T m ≠ ⊤ → rankOne F → delayed T F m → spectralRadius ℂ (T+F) = 0 →
    ∀ r : ℕ, 0 < r → (sharesBlock T F r ↔ shared T F ∨ 1 < r.gcd m)
```

</details>

## 12. [`Proof.shift_rates`](../../projects/delayed-feedback/Proof.lean#L138)

```lean
∀ (m p : ℕ), Questions.ShiftRates m p
```

Local references include [`Questions.ShiftRates`](../../projects/delayed-feedback/Questions.lean#L120).

<details>
<summary>Read the definition in the question file</summary>

```lean
def ShiftRates (m p : ℕ) : Prop :=
  0 < m → 0 < p → ∃ T : C0 →L[ℂ] C0, shiftFormula T m p ∧
    (∀ n : ℕ, ‖T^n‖ = (height m p n)⁻¹) ∧
    (∀ k : ℕ, 0 < k →
      (k*p < m → tau T k = ⊤) ∧
      (k*p = m → tau T k = ENNReal.ofReal (p * Real.exp 1)) ∧
      (m < k*p → tau T k = 0))
```

</details>

## 13. [`Proof.separation`](../../projects/delayed-feedback/Proof.lean#L146)

```lean
Questions.Separation
```

Local references include [`Questions.Separation`](../../projects/delayed-feedback/Questions.lean#L128).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Separation : Prop :=
  ∃ T F : C0 →L[ℂ] C0, shiftFormula T 3 2 ∧
    (∀ y : C0, ∀ i : ℕ, F y i = if i = 0 then y 1 else 0) ∧
    tau T 1 = ⊤ ∧ tau T 2 = 0 ∧ spectralRadius ℂ T = 0 ∧
    rankOne F ∧ F^2 = 0 ∧ spectralRadius ℂ (T+F) = 0
```

</details>

## 14. [`Proof.sharp`](../../projects/delayed-feedback/Proof.lean#L160)

```lean
∀ (m : ℕ), Questions.Sharp m
```

Local references include [`Questions.Sharp`](../../projects/delayed-feedback/Questions.lean#L139).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Sharp (m : ℕ) : Prop :=
  0 < m → ∃ T F : C0 →L[ℂ] C0, model T F m ∧
    rankOne F ∧ delayed T F m ∧ F*T^(m-1)*F = F ∧
    tau T m = ENNReal.ofReal (Real.exp 1) ∧
    spectralRadius ℂ T = 0 ∧ spectralRadius ℂ (T+F) = 0 ∧ K T F = {0,1} ∧
    hasPart T ∧ ¬shared T F ∧
    (∀ r : ℕ, 0 < r → (sharesBlock T F r ↔ 1 < r.gcd m))
```

</details>

## 15. [`Proof.all_spaces`](../../projects/delayed-feedback/Proof.lean#L174)

```lean
∀ (m : ℕ), Questions.AllSpaces m
```

Local references include [`Questions.AllSpaces`](../../projects/delayed-feedback/Questions.lean#L147).

<details>
<summary>Read the definition in the question file</summary>

```lean
def AllSpaces (m : ℕ) : Prop :=
  0 < m → ∃ T F : C0 →L[ℂ] C0, model T F m ∧
    ∀ r : ℕ, 0 < r →
    (∀ M : Submodule ℂ C0, IsClosed (M : Set C0) ∧ allBlocks T F r M ↔
      ∃ S : Set ℕ, S ⊆ Set.Iio (r.gcd m) ∧
        ∀ y : C0, y ∈ M ↔ ∀ i : ℕ, y i ≠ 0 → i % (r.gcd m) ∈ S) ∧
    Nat.card {M : Submodule ℂ C0 // IsClosed (M : Set C0) ∧ allBlocks T F r M} = 2^(r.gcd m)
```

</details>
