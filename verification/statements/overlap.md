# Statements in overlap

[Project](../../projects/overlap/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 21 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.reconstruction`](../../projects/overlap/Proof.lean#L47)

```lean
Questions.Reconstruction
```

Local references include [`Questions.Reconstruction`](../../projects/overlap/Questions.lean#L42).

## 2. [`Proof.joint`](../../projects/overlap/Proof.lean#L50)

```lean
Questions.Joint
```

Local references include [`Questions.Joint`](../../projects/overlap/Questions.lean#L48).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Joint : Prop :=
  ∀ M N K L, Rigid M K → Rigid N L →
    close (K ⊔ L) = field (M ⊔ N) ∧ Rigid (M ⊔ N) (close (K ⊔ L))
```

</details>

## 3. [`Proof.common`](../../projects/overlap/Proof.lean#L53)

```lean
Questions.Discrepancy → Questions.Common
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Common`](../../projects/overlap/Questions.lean#L44).

## 4. [`Proof.modularity`](../../projects/overlap/Proof.lean#L57)

```lean
Questions.Discrepancy → Questions.Modularity
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Modularity`](../../projects/overlap/Questions.lean#L52).

## 5. [`Proof.compatible`](../../projects/overlap/Proof.lean#L60)

```lean
Questions.Discrepancy → Questions.Compatible
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Compatible`](../../projects/overlap/Questions.lean#L56).

## 6. [`Proof.shared`](../../projects/overlap/Proof.lean#L63)

```lean
Questions.Discrepancy → Questions.SharedBase
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.SharedBase`](../../projects/overlap/Questions.lean#L66).

## 7. [`Proof.relative`](../../projects/overlap/Proof.lean#L67)

```lean
Questions.Discrepancy → Questions.RelativeTest
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.RelativeTest`](../../projects/overlap/Questions.lean#L69).

## 8. [`Proof.cheng`](../../projects/overlap/Proof.lean#L71)

```lean
Questions.Discrepancy → Questions.Cheng
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Cheng`](../../projects/overlap/Questions.lean#L87).

## 9. [`Proof.towers`](../../projects/overlap/Proof.lean#L75)

```lean
Questions.Discrepancy → Questions.RelativeTowers
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.RelativeTowers`](../../projects/overlap/Questions.lean#L89).

## 10. [`Proof.both`](../../projects/overlap/Proof.lean#L81)

```lean
Questions.Discrepancy → Questions.Both
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Both`](../../projects/overlap/Questions.lean#L94).

## 11. [`Proof.separation`](../../projects/overlap/Proof.lean#L86)

```lean
Questions.Discrepancy → Questions.Separation
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Separation`](../../projects/overlap/Questions.lean#L100).

## 12. [`Proof.exponentials`](../../projects/overlap/Proof.lean#L91)

```lean
Questions.Discrepancy → Questions.Exponentials
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Exponentials`](../../projects/overlap/Questions.lean#L105).

## 13. [`Proof.recipe`](../../projects/overlap/Proof.lean#L97)

```lean
Questions.Discrepancy → Questions.Recipe
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Recipe`](../../projects/overlap/Questions.lean#L125).

## 14. [`Proof.absolute`](../../projects/overlap/Proof.lean#L100)

```lean
Questions.Discrepancy → Questions.Absolute
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Absolute`](../../projects/overlap/Questions.lean#L129).

## 15. [`Proof.optimal`](../../projects/overlap/Proof.lean#L103)

```lean
Questions.Discrepancy → Questions.Optimal
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Optimal`](../../projects/overlap/Questions.lean#L133).

## 16. [`Proof.compare`](../../projects/overlap/Proof.lean#L106)

```lean
Questions.Discrepancy → Questions.Compare
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Compare`](../../projects/overlap/Questions.lean#L139).

## 17. [`Proof.histories`](../../projects/overlap/Proof.lean#L115)

```lean
Questions.Discrepancy → Questions.Histories
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Histories`](../../projects/overlap/Questions.lean#L148).

## 18. [`Proof.forest`](../../projects/overlap/Proof.lean#L118)

```lean
Questions.Discrepancy → Questions.Forest
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Forest`](../../projects/overlap/Questions.lean#L150).

## 19. [`Proof.delay`](../../projects/overlap/Proof.lean#L124)

```lean
Questions.Discrepancy → Questions.Delay
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Delay`](../../projects/overlap/Questions.lean#L156).

## 20. [`Proof.prefixes`](../../projects/overlap/Proof.lean#L127)

```lean
Questions.Discrepancy → Questions.Prefixes
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Prefixes`](../../projects/overlap/Questions.lean#L162).

## 21. [`Proof.relations`](../../projects/overlap/Proof.lean#L130)

```lean
Questions.Discrepancy → Questions.Relations
```

Local references include [`Questions.Discrepancy`](../../projects/overlap/Questions.lean#L25), [`Questions.Relations`](../../projects/overlap/Questions.lean#L170).
