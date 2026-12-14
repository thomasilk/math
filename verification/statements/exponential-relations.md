# Statements in exponential-relations

[Project](../../projects/exponential-relations/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 37 types after importing `Clients`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`MathLab.ExpCycle.Client.test`](../../projects/exponential-relations/Clients.lean#L24)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {ι : Type} (z : ι → ℂ),
    (∀ (i : ι), z i ∈ MathLab.ExpCycle.universePoints) →
      (AlgebraicIndependent (↥MathLab.ExpCycle.Liouvillian) z ↔
        MathLab.ExpCycle.DifferentLines z)
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.universePoints`](../../projects/exponential-relations/MathLab/CycleDiagrams.lean#L19), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ExpCycle.DifferentLines`](../../projects/exponential-relations/MathLab/CycleLines.lean#L16).

## 2. [`MathLab.ExpCycle.Client.relations`](../../projects/exponential-relations/Clients.lean#L28)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {ι : Type} (z : ι → ℂ),
    (∀ (i : ι), z i ∈ MathLab.ExpCycle.universePoints) →
      RingHom.ker (MvPolynomial.aeval z) = Ideal.span (MathLab.ExpCycle.linearPairs z)
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.universePoints`](../../projects/exponential-relations/MathLab/CycleDiagrams.lean#L19), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ExpCycle.linearPairs`](../../projects/exponential-relations/MathLab/CycleRelations.lean#L17).

## 3. [`MathLab.ExpCycle.Client.normalized_values`](../../projects/exponential-relations/Clients.lean#L32)

```lean
MathLab.ExpCycle.Discrepancy → AlgebraicIndependent ↥MathLab.ExpCycle.Liouvillian fun i => ↑i
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ExpCycle.normalized`](../../projects/exponential-relations/MathLab/CycleNormalize.lean#L15).

## 4. [`MathLab.ExpCycle.Client.same_degree`](../../projects/exponential-relations/Clients.lean#L36)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {d : ℕ}, d ≠ 0 → AlgebraicIndependent ↥MathLab.ExpCycle.Liouvillian fun i => ↑i
```

Local references include [`MathLab.ExpCycle.rootsOfDegree`](../../projects/exponential-relations/MathLab/CycleApplications.lean#L17), [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20).

## 5. [`MathLab.ExpCycle.Client.W`](../../projects/exponential-relations/Clients.lean#L40)

```lean
MathLab.ExpCycle.Discrepancy → AlgebraicIndependent ↥MathLab.ExpCycle.Liouvillian fun i => ↑i
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ExpCycle.lambert`](../../projects/exponential-relations/MathLab/CycleLambert.lean#L13).

## 6. [`MathLab.ExpCycle.Client.cycles`](../../projects/exponential-relations/Clients.lean#L43)

```lean
MathLab.ExpCycle.Discrepancy → AlgebraicIndependent ↥MathLab.ExpCycle.Liouvillian fun i => ↑i
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20).

## 7. [`MathLab.ExpCycle.Client.real_example`](../../projects/exponential-relations/Clients.lean#L47)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {z : ℝ × ℝ},
    MathLab.ExpCycle.system z → AlgebraicIndependent ↥MathLab.ExpCycle.Liouvillian fun i => ↑i
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ExpCycle.system`](../../projects/exponential-relations/MathLab/CycleExample.lean#L18).

## 8. [`MathLab.ClosedTuples.Client.logs`](../../projects/exponential-relations/Clients.lean#L59)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {ι : Type} (z : ι → ℂ),
    (∀ (i : ι), Complex.exp (z i) ∈ MathLab.ClosedTuples.A) →
      (AlgebraicIndependent (↥MathLab.ExpCycle.Liouvillian) z ↔
        MathLab.ClosedTuples.Products MathLab.ExpCycle.Liouvillian (Complex.exp ∘ z))
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ClosedTuples.A`](../../projects/exponential-relations/MathLab/FieldEnvelope.lean#L17), [`MathLab.ClosedTuples.Products`](../../projects/exponential-relations/MathLab/FieldRelations.lean#L58).

## 9. [`MathLab.ClosedTuples.Client.exponentials`](../../projects/exponential-relations/Clients.lean#L63)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {ι : Type} (z : ι → ℂ),
    (∀ (i : ι), z i ∈ MathLab.ClosedTuples.A) →
      (AlgebraicIndependent (↥MathLab.ClosedTuples.A) (Complex.exp ∘ z) ↔
        MathLab.ClosedTuples.IndependentMod MathLab.ClosedTuples.W z)
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ClosedTuples.A`](../../projects/exponential-relations/MathLab/FieldEnvelope.lean#L17), [`MathLab.ClosedTuples.IndependentMod`](../../projects/exponential-relations/MathLab/FieldForward.lean#L15), [`MathLab.ClosedTuples.W`](../../projects/exponential-relations/MathLab/FieldLogs.lean#L13).

## 10. [`MathLab.ClosedTuples.Client.log_relations`](../../projects/exponential-relations/Clients.lean#L67)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {ι : Type} (z : ι → ℂ),
    (∀ (i : ι), Complex.exp (z i) ∈ MathLab.ClosedTuples.A) →
      RingHom.ker (MvPolynomial.aeval z) = Ideal.span (MathLab.ClosedTuples.affineRelations z)
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ClosedTuples.affineRelations`](../../projects/exponential-relations/MathLab/FieldAffine.lean#L60), [`MathLab.ClosedTuples.A`](../../projects/exponential-relations/MathLab/FieldEnvelope.lean#L17).

## 11. [`MathLab.ClosedTuples.Client.exp_relations`](../../projects/exponential-relations/Clients.lean#L71)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {ι : Type} (z : ι → ℂ),
    (∀ (i : ι), z i ∈ MathLab.ClosedTuples.A) →
      (MvPolynomial.aeval (Complex.exp ∘ z)).toLinearMap.ker =
        Submodule.span (↥MathLab.ClosedTuples.A) (MathLab.ClosedTuples.binomials z)
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ClosedTuples.binomials`](../../projects/exponential-relations/MathLab/FieldBinomials.lean#L20), [`MathLab.ClosedTuples.A`](../../projects/exponential-relations/MathLab/FieldEnvelope.lean#L17).

## 12. [`MathLab.ClosedTuples.Client.recovery`](../../projects/exponential-relations/Clients.lean#L75)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ (x : ℂ),
    x ∈ MathLab.ExpCycle.Liouvillian ↔
      Complex.exp x ∈ MathLab.ClosedTuples.A ∧ Complex.exp (x ^ 2) ∈ MathLab.ClosedTuples.A
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ClosedTuples.A`](../../projects/exponential-relations/MathLab/FieldEnvelope.lean#L17).

## 13. [`MathLab.ClosedTuples.Client.lines`](../../projects/exponential-relations/Clients.lean#L78)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {ι : Type} (z : ι → ℂ),
    (∀ (i : ι), Complex.exp (z i) ∈ MathLab.ClosedTuples.E) →
      (AlgebraicIndependent (↥MathLab.ExpCycle.Liouvillian) z ↔
        (∀ (i : ι), Complex.exp (z i) ∉ MathLab.ExpCycle.Liouvillian) ∧
          ∀ (i j : ι),
            i ≠ j → Complex.exp (z i) / Complex.exp (z j) ∉ MathLab.ExpCycle.Liouvillian)
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ClosedTuples.E`](../../projects/exponential-relations/MathLab/FieldSpan.lean#L16).

## 14. [`MathLab.ClosedTuples.Client.forest`](../../projects/exponential-relations/Clients.lean#L83)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {ι : Type} {z : ι → ℂ} (f : MathLab.ClosedTuples.Forest z),
    AlgebraicIndependent (↥MathLab.ExpCycle.Liouvillian) z
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ClosedTuples.Forest`](../../projects/exponential-relations/MathLab/FieldForest.lean#L18).

## 15. [`MathLab.ClosedTuples.Client.together`](../../projects/exponential-relations/Clients.lean#L86)

```lean
MathLab.ExpCycle.Discrepancy →
  AlgebraicIndependent (↥MathLab.ExpCycle.Liouvillian)
    (Sum.elim
      (MathLab.ClosedTuples.stackValues
        (MathLab.ClosedTuples.waves MathLab.ClosedTuples.nodes))
      MathLab.ClosedTuples.nodes)
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20), [`MathLab.ClosedTuples.Nonlinear`](../../projects/exponential-relations/MathLab/FieldCombined.lean#L28), [`MathLab.ClosedTuples.waves`](../../projects/exponential-relations/MathLab/FieldCombined.lean#L30), [`MathLab.ClosedTuples.layer`](../../projects/exponential-relations/MathLab/FieldHeights.lean#L31), [`MathLab.ClosedTuples.stackValues`](../../projects/exponential-relations/MathLab/FieldHeights.lean#L39), [`MathLab.ClosedTuples.nodes`](../../projects/exponential-relations/MathLab/FieldRealTree.lean#L57).

## 16. [`MathLab.ClosedTuples.Client.heights`](../../projects/exponential-relations/Clients.lean#L90)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ (t : ℝ),
    0 < t →
      Real.exp t = t + 2 →
        AlgebraicIndependent (↥Questions.F)
          (Sum.elim (Questions.allUpper t) (Questions.atWord t))
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`Questions.F`](../../projects/exponential-relations/Questions.lean#L29), [`Questions.atWord`](../../projects/exponential-relations/Questions.lean#L85), [`Questions.Level`](../../projects/exponential-relations/Questions.lean#L94), [`Questions.allUpper`](../../projects/exponential-relations/Questions.lean#L102).

## 17. [`MathLab.LogCode.Client.infinite_family`](../../projects/exponential-relations/Clients.lean#L102)

```lean
MathLab.ExpCycle.Discrepancy →
  AlgebraicIndependent ↥MathLab.ExpCycle.Liouvillian fun w => ↑(MathLab.LogCode.X w)
```

Local references include [`MathLab.LogCode.Word`](../../projects/exponential-relations/MathLab/CodePeriodic.lean#L59), [`MathLab.LogCode.X`](../../projects/exponential-relations/MathLab/CodePeriodic.lean#L89), [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20).

## 18. [`MathLab.LogCode.Client.repeats`](../../projects/exponential-relations/Clients.lean#L106)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {b c : ℕ → ℕ} {t : ℝ},
    MathLab.LogCode.Names b t →
      MathLab.LogCode.Names c t →
        MathLab.LogCode.Repeats b → MathLab.LogCode.Repeats c → b = c
```

Local references include [`MathLab.LogCode.Names`](../../projects/exponential-relations/MathLab/CodeBounded.lean#L20), [`MathLab.LogCode.Repeats`](../../projects/exponential-relations/MathLab/CodePeriodic.lean#L26), [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20).

## 19. [`MathLab.LogCode.Client.nonrepeating`](../../projects/exponential-relations/Clients.lean#L110)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {b : ℕ → ℕ} {t : ℝ},
    MathLab.LogCode.Names b t → ↑t ∈ MathLab.ExpCycle.Liouvillian → ¬MathLab.LogCode.Repeats b
```

Local references include [`MathLab.LogCode.Names`](../../projects/exponential-relations/MathLab/CodeBounded.lean#L20), [`MathLab.LogCode.Repeats`](../../projects/exponential-relations/MathLab/CodePeriodic.lean#L26), [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20).

## 20. [`MathLab.LogCode.Client.two_orbit`](../../projects/exponential-relations/Clients.lean#L114)

```lean
MathLab.ExpCycle.Discrepancy →
  AlgebraicIndependent ↥MathLab.ExpCycle.Numbers fun n => ↑(MathLab.LogCode.orbit 2 (n + 1))
```

Local references include [`MathLab.LogCode.orbit`](../../projects/exponential-relations/MathLab/CodePaths.lean#L55), [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Numbers`](../../projects/exponential-relations/MathLab/CyclePolynomial.lean#L15).

## 21. [`MathLab.LogCode.Client.many_orbits`](../../projects/exponential-relations/Clients.lean#L117)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {ι : Type} {t : ℂ},
    t ∈ MathLab.ExpCycle.Numbers →
      t ≠ 0 →
        ∀ {b : ι → ℕ → ℕ} {x : ι → ℕ → ℝ},
          (∀ (i : ι), MathLab.LogCode.Fits (b i) (x i)) →
            (∀ (i : ι), ↑(x i 0) = t) →
              ∀ (n : ι → ℕ),
                (AlgebraicIndependent ↥(MathLab.LogCode.H 1) fun i => ↑(x i (n i + 2))) ↔
                  Function.Injective fun i => MathLab.LogCode.address (b i) (n i)
```

Local references include [`MathLab.LogCode.Fits`](../../projects/exponential-relations/MathLab/CodeBounded.lean#L16), [`MathLab.LogCode.H`](../../projects/exponential-relations/MathLab/CodeFactors.lean#L17), [`MathLab.LogCode.History`](../../projects/exponential-relations/MathLab/CodeHistory.lean#L16), [`MathLab.LogCode.address`](../../projects/exponential-relations/MathLab/CodeTree.lean#L22), [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Numbers`](../../projects/exponential-relations/MathLab/CyclePolynomial.lean#L15).

## 22. [`MathLab.LogCode.Client.paths`](../../projects/exponential-relations/Clients.lean#L124)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {z : ℕ → ℂ} {I : Set ℕ},
    MathLab.ElPaths.Path z I → AlgebraicIndependent ↥MathLab.ExpCycle.Numbers fun i => z ↑i
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Numbers`](../../projects/exponential-relations/MathLab/CyclePolynomial.lean#L15), [`MathLab.ElPaths.Path`](../../projects/exponential-relations/MathLab/DepthIndependent.lean#L17).

## 23. [`MathLab.LogCode.Client.visits`](../../projects/exponential-relations/Clients.lean#L128)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {z : ℕ → ℂ} {i j d : ℕ},
    MathLab.ElPaths.Walk z i j →
      z i ∈ MathLab.ElPaths.stair d → z j ∈ MathLab.ElPaths.stair d → j ≤ i + d
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ElPaths.Walk`](../../projects/exponential-relations/MathLab/DepthInterval.lean#L17), [`MathLab.ElPaths.stair`](../../projects/exponential-relations/MathLab/DepthStairs.lean#L17).

## 24. [`MathLab.LogCode.Client.cutoff`](../../projects/exponential-relations/Clients.lean#L132)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {z : ℕ → ℂ} {d : ℕ},
    (∀ (i : ℕ), MathLab.ExpCycle.Edge (z i) (z (i + 1))) →
      z 0 ∈ MathLab.ElPaths.rounds d →
        AlgebraicIndependent ↥(MathLab.ElPaths.rounds d) fun k => z (2 * d + 1 + k)
```

Local references include [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Edge`](../../projects/exponential-relations/MathLab/CycleEdges.lean#L13), [`MathLab.ElPaths.rounds`](../../projects/exponential-relations/MathLab/DepthLevels.lean#L47).

## 25. [`MathLab.LogCode.Client.no_recurrence`](../../projects/exponential-relations/Clients.lean#L137)

```lean
MathLab.ExpCycle.Discrepancy →
  ∀ {b : ℕ → ℕ} {t : ℝ},
    MathLab.LogCode.Names b t →
      ↑t ∈ MathLab.ExpCycle.Liouvillian →
        ∀ {m : ℕ} (p : Fin m → Polynomial ℂ) (q : Polynomial ℂ),
          q ≠ 0 →
            ∀ (N : ℕ),
              ∃ n,
                N ≤ n ∧
                  ∑ i, Polynomial.eval (↑n) (p i) * ↑(b (n + ↑i)) ≠
                    Polynomial.eval (↑n) q * ↑(b (n + m))
```

Local references include [`MathLab.LogCode.Names`](../../projects/exponential-relations/MathLab/CodeBounded.lean#L20), [`MathLab.ExpCycle.Discrepancy`](../../projects/exponential-relations/MathLab/CycleDerivative.lean#L20), [`MathLab.ExpCycle.Liouvillian`](../../projects/exponential-relations/MathLab/CycleElementary.lean#L20).

## 26. [`MathLab.Outer.Client.equations`](../../projects/exponential-relations/Clients.lean#L153)

```lean
OutsideQuestions.Discrepancy →
  ∀ (t a b c d : ℂ) (P Q : Polynomial ℂ),
    OutsideQuestions.Equation t a b P →
      OutsideQuestions.Equation t c d Q → a = c ∧ b = d ∧ P = Q
```

Local references include [`OutsideQuestions.Discrepancy`](../../projects/exponential-relations/OutsideQuestions.lean#L22), [`OutsideQuestions.Equation`](../../projects/exponential-relations/OutsideQuestions.lean#L45).

## 27. [`MathLab.Outer.Client.family`](../../projects/exponential-relations/Clients.lean#L158)

```lean
OutsideQuestions.Discrepancy →
  AlgebraicIndependent ↥OutsideQuestions.L fun i =>
    if i.2 = true then ↑i.1 else Complex.exp ↑i.1
```

Local references include [`OutsideQuestions.Discrepancy`](../../projects/exponential-relations/OutsideQuestions.lean#L22), [`OutsideQuestions.L`](../../projects/exponential-relations/OutsideQuestions.lean#L40), [`OutsideQuestions.Solutions`](../../projects/exponential-relations/OutsideQuestions.lean#L50).

## 28. [`MathLab.Outer.Client.three`](../../projects/exponential-relations/Clients.lean#L163)

```lean
OutsideQuestions.Discrepancy →
  ∀ {x : ℝ},
    0 < x →
      Real.exp x + Real.exp (x ^ 2) = 3 →
        AlgebraicIndependent ↥OutsideQuestions.L fun b =>
          if b = true then ↑x else Complex.exp ↑x
```

Local references include [`OutsideQuestions.Discrepancy`](../../projects/exponential-relations/OutsideQuestions.lean#L22), [`OutsideQuestions.L`](../../projects/exponential-relations/OutsideQuestions.lean#L40).

## 29. [`MathLab.Outer.Client.array`](../../projects/exponential-relations/Clients.lean#L167)

```lean
OutsideQuestions.Discrepancy →
  ∀ {ι : Type} (x : ι → ℝ) (n : ι → ℕ) (c : ι → ℝ),
    (∀ (i : ι), 0 < x i) →
      (∀ (i : ι), 2 ≤ n i) →
        (∀ (i : ι), 2 < c i) →
          (∀ (i : ι), IsAlgebraic ℚ ↑(c i)) →
            (∀ (i : ι), Real.exp (x i) + Real.exp (x i ^ n i) = c i) →
              ((AlgebraicIndependent ↥OutsideQuestions.L fun j =>
                  if j.2 = true then ↑(x j.1) else Complex.exp ↑(x j.1)) ↔
                Function.Injective fun i => (n i, c i))
```

Local references include [`OutsideQuestions.Discrepancy`](../../projects/exponential-relations/OutsideQuestions.lean#L22), [`OutsideQuestions.L`](../../projects/exponential-relations/OutsideQuestions.lean#L40).

## 30. [`MathLab.Outer.Client.seed`](../../projects/exponential-relations/Clients.lean#L176)

```lean
OutsideQuestions.Discrepancy →
  ∃! x,
    0 < x ∧
      Real.exp x + Real.exp (x ^ 2) = 3 ∧
        AlgebraicIndependent ↥OutsideQuestions.L fun b =>
          if b = true then ↑x else Complex.exp ↑x
```

Local references include [`OutsideQuestions.Discrepancy`](../../projects/exponential-relations/OutsideQuestions.lean#L22), [`OutsideQuestions.L`](../../projects/exponential-relations/OutsideQuestions.lean#L40).

## 31. [`MathLab.Blocks.Client.classify`](../../projects/exponential-relations/Clients.lean#L189)

```lean
BlocksQuestions.Discrepancy → BlocksQuestions.Classification
```

Local references include [`BlocksQuestions.Discrepancy`](../../projects/exponential-relations/BlocksQuestions.lean#L22), [`BlocksQuestions.Classification`](../../projects/exponential-relations/BlocksQuestions.lean#L65).

## 32. [`MathLab.Blocks.Client.coefficients`](../../projects/exponential-relations/Clients.lean#L190)

```lean
BlocksQuestions.Discrepancy → BlocksQuestions.Coefficients
```

Local references include [`BlocksQuestions.Discrepancy`](../../projects/exponential-relations/BlocksQuestions.lean#L22), [`BlocksQuestions.Coefficients`](../../projects/exponential-relations/BlocksQuestions.lean#L72).

## 33. [`MathLab.Blocks.Client.monomials`](../../projects/exponential-relations/Clients.lean#L191)

```lean
BlocksQuestions.Discrepancy → BlocksQuestions.Monomials
```

Local references include [`BlocksQuestions.Discrepancy`](../../projects/exponential-relations/BlocksQuestions.lean#L22), [`BlocksQuestions.Monomials`](../../projects/exponential-relations/BlocksQuestions.lean#L92).

## 34. [`MathLab.Blocks.Client.unique`](../../projects/exponential-relations/Clients.lean#L192)

```lean
BlocksQuestions.Discrepancy → BlocksQuestions.Unique
```

Local references include [`BlocksQuestions.Discrepancy`](../../projects/exponential-relations/BlocksQuestions.lean#L22), [`BlocksQuestions.Unique`](../../projects/exponential-relations/BlocksQuestions.lean#L99).

## 35. [`MathLab.Blocks.Client.real`](../../projects/exponential-relations/Clients.lean#L193)

```lean
BlocksQuestions.Discrepancy → BlocksQuestions.RealTest
```

Local references include [`BlocksQuestions.Discrepancy`](../../projects/exponential-relations/BlocksQuestions.lean#L22), [`BlocksQuestions.RealTest`](../../projects/exponential-relations/BlocksQuestions.lean#L124).

## 36. [`MathLab.Blocks.Client.series`](../../projects/exponential-relations/Clients.lean#L194)

```lean
BlocksQuestions.Discrepancy → BlocksQuestions.Series
```

Local references include [`BlocksQuestions.Discrepancy`](../../projects/exponential-relations/BlocksQuestions.lean#L22), [`BlocksQuestions.Series`](../../projects/exponential-relations/BlocksQuestions.lean#L137).

## 37. [`MathLab.Blocks.Client.seed`](../../projects/exponential-relations/Clients.lean#L195)

```lean
BlocksQuestions.Discrepancy → BlocksQuestions.Seed
```

Local references include [`BlocksQuestions.Discrepancy`](../../projects/exponential-relations/BlocksQuestions.lean#L22), [`BlocksQuestions.Seed`](../../projects/exponential-relations/BlocksQuestions.lean#L161).
