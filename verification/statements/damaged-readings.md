# Statements in damaged-readings

[Project](../../projects/damaged-readings/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 63 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.exactCost`](../../projects/damaged-readings/Proof.lean#L80)

```lean
Questions.ExactCost
```

Local references include [`Questions.ExactCost`](../../projects/damaged-readings/Questions.lean#L59).

<details>
<summary>Read the definition in the question file</summary>

```lean
def ExactCost : Prop :=
  ∀ (K I : Type) [Field K] [Fintype I] (S : Finset K) (W : K → Space K I)
    (y : K) (P : Space K I) (c : ℕ), possible S W y P c ↔ bill S W y P ≤ c
```

</details>

## 2. [`Proof.pointMatters`](../../projects/damaged-readings/Proof.lean#L95)

```lean
Questions.PointMatters
```

Local references include [`Questions.PointMatters`](../../projects/damaged-readings/Questions.lean#L65).

<details>
<summary>Read the definition in the question file</summary>

```lean
def PointMatters : Prop :=
  ∃ (S : Finset ℚ) (W : ℚ → Space ℚ (Fin 2)) (P : Space ℚ (Fin 2)),
    S = {0,1} ∧ finrank ℚ P = 1 ∧ bill S W 0 P = 2 ∧ bill S W 2 P = 1
```

</details>

## 3. [`MathLab.Recovery.readout`](../../projects/damaged-readings/MathLab/RecoverJet.lean#L34)

```lean
∀ {K I : Type} [inst : Field K] (s : Finset K) (W : MathLab.Recovery.Reports K I) (r : I → ℤ)
  (y : K) (d : ℤ),
  MathLab.Recovery.fiber s W r y d =
    MathLab.Recovery.window s W r y d ⊔
      Submodule.map (MathLab.Recovery.jet I y)
        (MathLab.Recovery.fits s W r d ⊓ (MathLab.Recovery.atPoint y).ker)
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.atPoint`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L26), [`MathLab.Recovery.fits`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L67), [`MathLab.Recovery.window`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L80), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.jet`](../../projects/damaged-readings/MathLab/RecoverJet.lean#L15).

## 4. [`MathLab.Recovery.difference`](../../projects/damaged-readings/MathLab/RecoverLoss.lean#L79)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] (s : Finset K) (y : K)
  (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (d : ℤ),
  Module.finrank K ↥(MathLab.Recovery.fiber s W r y d) +
      Module.finrank K ↥(MathLab.Recovery.fits s W r (d - 1)) =
    Module.finrank K ↥(MathLab.Recovery.fits s W r d)
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.fits`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L67), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104).

## 5. [`MathLab.Recovery.uniform_rank`](../../projects/damaged-readings/MathLab/RecoverLoss.lean#L91)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] (s : Finset K) (y z : K)
  (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (d : ℤ),
  Module.finrank K ↥(MathLab.Recovery.fiber s W r y d) =
    Module.finrank K ↥(MathLab.Recovery.fiber s W r z d)
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104).

## 6. [`MathLab.Recovery.root_test`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L49)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {r : I → ℤ} {d e : ℤ} (s : Finset K)
  {f g : MathLab.Recovery.Curve K I},
  (∀ (i : I), MathLab.Recovery.within (f i) (d + r i)) →
    (∀ (i : I), MathLab.Recovery.within (g i) (e + (-r) i)) →
      (∀ x ∈ s,
          ∑ i, (MathLab.Recovery.atPoint x) g i * (MathLab.Recovery.atPoint x) f i = 0) →
        d + e < ↑s.card → ∑ i, g i * f i = 0
```

Local references include [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.atPoint`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L26), [`MathLab.Recovery.within`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L35).

## 7. [`MathLab.Recovery.dual`](../../projects/damaged-readings/MathLab/RecoverDual.lean#L62)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] (s : Finset K) (y : K)
  (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (d : ℤ),
  MathLab.Recovery.fiber s (MathLab.Recovery.tests W) (-r) y (↑s.card - 1 - d) =
    MathLab.Recovery.perp (MathLab.Recovery.fiber s W r y d)
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.perp`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L13), [`MathLab.Recovery.tests`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L16).

## 8. [`MathLab.Recovery.conservation`](../../projects/damaged-readings/MathLab/RecoverDual.lean#L20)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {r : I → ℤ} {m : ℕ},
  MathLab.Recovery.covers r m →
    ∀ (s : Finset K) (y : K) (W : MathLab.Recovery.Reports K I),
      MathLab.Recovery.total s W r y m =
        MathLab.Recovery.load s W + MathLab.Recovery.offset r m
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.covers`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L15), [`MathLab.Recovery.total`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L26), [`MathLab.Recovery.load`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L29), [`MathLab.Recovery.offset`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L30).

## 9. [`MathLab.Recovery.no_shift`](../../projects/damaged-readings/MathLab/RecoverDual.lean#L28)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] (s : Finset K) (y : K)
  (W : MathLab.Recovery.Reports K I),
  ∑ i ∈ Finset.range s.card, Module.finrank K ↥(MathLab.Recovery.fiber s W 0 y ↑i) =
    ∑ x ∈ s, Module.finrank K ↥(W x)
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104).

## 10. [`MathLab.Recovery.alternatives`](../../projects/damaged-readings/MathLab/RecoverErrors.lean#L87)

```lean
∀ {K I : Type} [inst : Field K] (s : Finset K) (W : MathLab.Recovery.Reports K I) (r : I → ℤ)
  (y : K) (d : ℤ) (x : I → K),
  x ∈ MathLab.Recovery.offered s W r y d ↔
    x ∈ MathLab.Recovery.window s W r y d ∨
      x ∈ MathLab.Recovery.window (s.erase y) W r y (d - 1)
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.window`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L80), [`MathLab.Recovery.offered`](../../projects/damaged-readings/MathLab/RecoverErrors.lean#L83).

## 11. [`MathLab.Recovery.all_answers`](../../projects/damaged-readings/MathLab/RecoverErrors.lean#L124)

```lean
∀ {K I : Type} [inst : Field K] (s : Finset K) (W : MathLab.Recovery.Reports K I) (r : I → ℤ)
  (y : K) (d : ℤ),
  Submodule.span K (MathLab.Recovery.offered s W r y d) = MathLab.Recovery.fiber s W r y d
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.offered`](../../projects/damaged-readings/MathLab/RecoverErrors.lean#L83).

## 12. [`MathLab.Recovery.plateau`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L38)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {V : MathLab.Recovery.Space K I} {r : I → ℤ} {u v d : ℤ}
  {y : K},
  MathLab.Recovery.supported s W r y u V →
    MathLab.Recovery.supported s (MathLab.Recovery.tests W) (-r) y v
        (MathLab.Recovery.perp V) →
      u ≤ d → d + v < ↑s.card → MathLab.Recovery.fiber s W r y d = V
```

Local references include [`MathLab.Recovery.supported`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L17), [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.perp`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L13), [`MathLab.Recovery.tests`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L16).

## 13. [`MathLab.Recovery.classification`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L49)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {V : MathLab.Recovery.Space K I} {r : I → ℤ} {y : K},
  MathLab.Recovery.explains s W r y V ↔ ∃ d, MathLab.Recovery.fiber s W r y d = V
```

Local references include [`MathLab.Recovery.explains`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L32), [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104).

## 14. [`MathLab.Recovery.unique`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L66)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {U V : MathLab.Recovery.Space K I} {r : I → ℤ} {y : K},
  MathLab.Recovery.explains s W r y U →
    MathLab.Recovery.explains s W r y V → Module.finrank K ↥U = Module.finrank K ↥V → U = V
```

Local references include [`MathLab.Recovery.explains`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L32), [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23).

## 15. [`MathLab.Recovery.decode`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L72)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {V : MathLab.Recovery.Space K I} {r : I → ℤ} {d : ℤ}
  {y : K},
  MathLab.Recovery.explains s W r y V →
    Module.finrank K ↥(MathLab.Recovery.fiber s W r y d) = Module.finrank K ↥V →
      MathLab.Recovery.fiber s W r y d = V
```

Local references include [`MathLab.Recovery.explains`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L32), [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104).

## 16. [`MathLab.Recovery.diagonal`](../../projects/damaged-readings/MathLab/RecoverAxes.lean#L84)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] (s : Finset K) (y : K) (G : K → Finset I)
  (r : I → ℤ) (d : ℤ),
  MathLab.Recovery.fiber s (MathLab.Recovery.axisData K G) r y d =
    MathLab.Recovery.axes K {i | ↑(MathLab.Recovery.misses s G i).card ≤ d + r i}
```

Local references include [`MathLab.Recovery.axes`](../../projects/damaged-readings/MathLab/RecoverAxes.lean#L13), [`MathLab.Recovery.axisData`](../../projects/damaged-readings/MathLab/RecoverAxes.lean#L23), [`MathLab.Recovery.misses`](../../projects/damaged-readings/MathLab/RecoverAxes.lean#L71), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104).

## 17. [`MathLab.Recovery.Five.exercise`](../../projects/damaged-readings/MathLab/RecoverFive.lean#L51)

```lean
(∀ a ∈ MathLab.Recovery.Five.sites,
    MathLab.Recovery.Five.input a ≠ MathLab.Recovery.Five.answer ∧
      Module.finrank ℚ ↥(MathLab.Recovery.Five.input a) = 3) ∧
  Module.finrank ℚ ↥MathLab.Recovery.Five.answer = 3 ∧
    (∀ (y : ℚ),
        MathLab.Recovery.fiber MathLab.Recovery.Five.sites MathLab.Recovery.Five.input 0 y 2 =
          MathLab.Recovery.Five.answer) ∧
      ∀ (y : ℚ) (V : MathLab.Recovery.Space ℚ (Fin 6)),
        MathLab.Recovery.explains MathLab.Recovery.Five.sites MathLab.Recovery.Five.input 0 y
            V →
          Module.finrank ℚ ↥V = 3 → V = MathLab.Recovery.Five.answer
```

Local references include [`MathLab.Recovery.explains`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L32), [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.Five.sites`](../../projects/damaged-readings/MathLab/RecoverFive.lean#L14), [`MathLab.Recovery.Five.input`](../../projects/damaged-readings/MathLab/RecoverFive.lean#L24), [`MathLab.Recovery.Five.answer`](../../projects/damaged-readings/MathLab/RecoverFive.lean#L25).

## 18. [`MathLab.Recovery.directed`](../../projects/damaged-readings/MathLab/RecoverContract.lean#L51)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] {r : I → ℤ} {m : ℕ},
  MathLab.Recovery.covers r m →
    ∀ (s : Finset K) (y : K) (W U : MathLab.Recovery.Reports K I),
      ∑ j ∈ Finset.range (MathLab.Recovery.width s m),
          MathLab.Recovery.missing (MathLab.Recovery.fiber s W r y (↑j - ↑m))
            (MathLab.Recovery.fiber s U r y (↑j - ↑m)) ≤
        ∑ a ∈ s, MathLab.Recovery.missing (W a) (U a)
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.missing`](../../projects/damaged-readings/MathLab/RecoverContract.lean#L16), [`MathLab.Recovery.covers`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L15), [`MathLab.Recovery.width`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L24).

## 19. [`MathLab.Recovery.contract`](../../projects/damaged-readings/MathLab/RecoverContract.lean#L70)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] {r : I → ℤ} {m : ℕ},
  MathLab.Recovery.covers r m →
    ∀ (s : Finset K) (y : K) (W U : MathLab.Recovery.Reports K I),
      ∑ j ∈ Finset.range (MathLab.Recovery.width s m),
          MathLab.Recovery.distance (MathLab.Recovery.fiber s W r y (↑j - ↑m))
            (MathLab.Recovery.fiber s U r y (↑j - ↑m)) ≤
        ∑ a ∈ s, MathLab.Recovery.distance (W a) (U a)
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.distance`](../../projects/damaged-readings/MathLab/RecoverContract.lean#L18), [`MathLab.Recovery.covers`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L15), [`MathLab.Recovery.width`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L24).

## 20. [`MathLab.Recovery.local_bound`](../../projects/damaged-readings/MathLab/RecoverMiddle.lean#L60)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] {p k : ℕ} (s : Finset K) (y : K)
  (W : MathLab.Recovery.Reports K I) (V : MathLab.Recovery.Space K I),
  k ≤ p + 1 →
    p + k ≤ s.card →
      k * MathLab.Recovery.distance (MathLab.Recovery.fiber s W 0 y ↑p) V ≤
        ∑ a ∈ s, MathLab.Recovery.distance (W a) V
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.distance`](../../projects/damaged-readings/MathLab/RecoverContract.lean#L18).

## 21. [`MathLab.Recovery.middle`](../../projects/damaged-readings/MathLab/RecoverMiddle.lean#L75)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] (s : Finset K) (y : K)
  (W : MathLab.Recovery.Reports K I) (V : MathLab.Recovery.Space K I),
  s.card * MathLab.Recovery.distance (MathLab.Recovery.fiber s W 0 y ↑(s.card / 2)) V ≤
    2 * ∑ a ∈ s, MathLab.Recovery.distance (W a) V
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.distance`](../../projects/damaged-readings/MathLab/RecoverContract.lean#L18).

## 22. [`MathLab.Recovery.stable`](../../projects/damaged-readings/MathLab/RecoverStability.lean#L60)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] (s : Finset K) (y : K)
  (W U : MathLab.Recovery.Reports K I) (r : I → ℤ) (t : Finset ℤ),
  {d ∈ t | MathLab.Recovery.fiber s W r y d ≠ MathLab.Recovery.fiber s U r y d}.card ≤
    MathLab.Recovery.changes s W U
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.changes`](../../projects/damaged-readings/MathLab/RecoverStability.lean#L30).

## 23. [`MathLab.Recovery.shared`](../../projects/damaged-readings/MathLab/RecoverStability.lean#L69)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] {s : Finset K}
  {W U : MathLab.Recovery.Reports K I} {A B : MathLab.Recovery.Space K I} {r : I → ℤ} {y : K}
  (t : Finset ℤ),
  (∀ d ∈ t, MathLab.Recovery.fiber s W r y d = A) →
    (∀ d ∈ t, MathLab.Recovery.fiber s U r y d = B) →
      t.card * MathLab.Recovery.distance A B ≤ MathLab.Recovery.changes s W U
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.distance`](../../projects/damaged-readings/MathLab/RecoverContract.lean#L18), [`MathLab.Recovery.changes`](../../projects/damaged-readings/MathLab/RecoverStability.lean#L30).

## 24. [`MathLab.Recovery.simultaneous`](../../projects/damaged-readings/MathLab/RecoverSimultaneous.lean#L39)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] (s : Finset K)
  (W U : MathLab.Recovery.Reports K I) (r : I → ℤ) (t : Finset ℤ),
  {d ∈ t | ∃ y, MathLab.Recovery.fiber s W r y d ≠ MathLab.Recovery.fiber s U r y d}.card ≤
    MathLab.Recovery.changes s W U
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.changes`](../../projects/damaged-readings/MathLab/RecoverStability.lean#L30).

## 25. [`MathLab.Recovery.preserves_curve`](../../projects/damaged-readings/MathLab/RecoverSimultaneous.lean#L55)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] {s : Finset K}
  {W U : MathLab.Recovery.Reports K I} {r : I → ℤ} (t : Finset ℤ)
  {V : MathLab.Recovery.Reports K I},
  (∀ d ∈ t, ∀ (y : K), MathLab.Recovery.fiber s W r y d = V y) →
    MathLab.Recovery.changes s W U < t.card →
      ∃ d ∈ t, ∀ (y : K), MathLab.Recovery.fiber s U r y d = V y
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.changes`](../../projects/damaged-readings/MathLab/RecoverStability.lean#L30).

## 26. [`MathLab.Recovery.width_iff`](../../projects/damaged-readings/MathLab/RecoverWidth.lean#L33)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {V : MathLab.Recovery.Space K I} {r : I → ℤ} {y : K}
  {l : ℕ},
  0 < l →
    ((∃ a b,
        a + b + ↑l ≤ ↑s.card ∧
          MathLab.Recovery.supported s W r y a V ∧
            MathLab.Recovery.supported s (MathLab.Recovery.tests W) (-r) y b
              (MathLab.Recovery.perp V)) ↔
      ∃ a, ∀ d ∈ MathLab.Recovery.slots a l, MathLab.Recovery.fiber s W r y d = V)
```

Local references include [`MathLab.Recovery.supported`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L17), [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.perp`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L13), [`MathLab.Recovery.tests`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L16), [`MathLab.Recovery.slots`](../../projects/damaged-readings/MathLab/RecoverWidth.lean#L15).

## 27. [`MathLab.Recovery.reserve`](../../projects/damaged-readings/MathLab/RecoverWidth.lean#L59)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W U : MathLab.Recovery.Reports K I} {V : MathLab.Recovery.Space K I} {r : I → ℤ} {y : K}
  {u v : ℤ},
  MathLab.Recovery.supported s W r y u V →
    MathLab.Recovery.supported s (MathLab.Recovery.tests W) (-r) y v
        (MathLab.Recovery.perp V) →
      u + v + ↑(MathLab.Recovery.changes s W U) < ↑s.card →
        ∃ d,
          u ≤ d ∧
            d + v < ↑s.card ∧
              ∀ (z : K), MathLab.Recovery.fiber s U r z d = MathLab.Recovery.fiber s W r z u
```

Local references include [`MathLab.Recovery.supported`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L17), [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.perp`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L13), [`MathLab.Recovery.tests`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L16), [`MathLab.Recovery.changes`](../../projects/damaged-readings/MathLab/RecoverStability.lean#L30).

## 28. [`MathLab.Recovery.recover_machine`](../../projects/damaged-readings/MathLab/RecoverMachine.lean#L47)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {J : Type} [inst_2 : Fintype J]
  {M : MathLab.Recovery.Machine K I J} {s : Finset K} {W : MathLab.Recovery.Reports K (I ⊕ J)}
  {h u v : ℕ} {d : ℤ},
  (∀ (j : J) (i : I), MathLab.Recovery.within (M j i) ↑h) →
    (∀ (i : I), (MathLab.Recovery.bad s W (MathLab.Recovery.col M i)).card ≤ u) →
      (∀ (j : J),
          (MathLab.Recovery.bad s (MathLab.Recovery.tests W)
                (MathLab.Recovery.checkRow M j)).card ≤
            v) →
        ↑u ≤ d →
          d + ↑h + ↑v < ↑s.card →
            ∀ (y : K),
              MathLab.Recovery.fiber s W (MathLab.Recovery.bias I J h) y d =
                MathLab.Recovery.graph M y
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.within`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L35), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.bad`](../../projects/damaged-readings/MathLab/RecoverErrors.lean#L16), [`MathLab.Recovery.Machine`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L15), [`MathLab.Recovery.bias`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L18), [`MathLab.Recovery.col`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L22), [`MathLab.Recovery.checkRow`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L26), [`MathLab.Recovery.graph`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L30), [`MathLab.Recovery.tests`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L16).

## 29. [`MathLab.Recovery.identify_machine`](../../projects/damaged-readings/MathLab/RecoverMachine.lean#L56)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {J : Type} [inst_2 : Fintype J]
  {M : MathLab.Recovery.Machine K I J} {s : Finset K} {W : MathLab.Recovery.Reports K (I ⊕ J)}
  {h u v : ℕ},
  (∀ (j : J) (i : I), MathLab.Recovery.within (M j i) ↑h) →
    (∀ (i : I), (MathLab.Recovery.bad s W (MathLab.Recovery.col M i)).card ≤ u) →
      (∀ (j : J),
          (MathLab.Recovery.bad s (MathLab.Recovery.tests W)
                (MathLab.Recovery.checkRow M j)).card ≤
            v) →
        u + h + v < s.card →
          ∀ (y : K),
            MathLab.Recovery.explains s W (MathLab.Recovery.bias I J h) y
              (MathLab.Recovery.graph M y)
```

Local references include [`MathLab.Recovery.explains`](../../projects/damaged-readings/MathLab/RecoverAnswers.lean#L32), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.within`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L35), [`MathLab.Recovery.bad`](../../projects/damaged-readings/MathLab/RecoverErrors.lean#L16), [`MathLab.Recovery.Machine`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L15), [`MathLab.Recovery.bias`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L18), [`MathLab.Recovery.col`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L22), [`MathLab.Recovery.checkRow`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L26), [`MathLab.Recovery.graph`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L30), [`MathLab.Recovery.tests`](../../projects/damaged-readings/MathLab/RecoverPair.lean#L16).

## 30. [`MathLab.Recovery.decode_table`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L85)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {J : Type} [inst_2 : Fintype J]
  {M : MathLab.Recovery.Machine K I J} {A : K → MathLab.Recovery.Table K I J} {s : Finset K}
  {h u v : ℕ} {d : ℤ},
  (∀ (j : J) (i : I), MathLab.Recovery.within (M j i) ↑h) →
    MathLab.Recovery.columnLimit s A M u →
      MathLab.Recovery.rowLimit s A M v →
        ↑u ≤ d →
          d + ↑h + ↑v < ↑s.card →
            ∀ (y : K),
              MathLab.Recovery.fiber s (MathLab.Recovery.observed A)
                  (MathLab.Recovery.bias I J h) y d =
                MathLab.Recovery.graph M y
```

Local references include [`MathLab.Recovery.within`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L35), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.Machine`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L15), [`MathLab.Recovery.bias`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L18), [`MathLab.Recovery.graph`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L30), [`MathLab.Recovery.Table`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L35), [`MathLab.Recovery.observed`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L37), [`MathLab.Recovery.columnLimit`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L79), [`MathLab.Recovery.rowLimit`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L82).

## 31. [`MathLab.Recovery.by_rank`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L94)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {J : Type} [inst_2 : Fintype J]
  {M : MathLab.Recovery.Machine K I J} {A : K → MathLab.Recovery.Table K I J} {s : Finset K}
  {h u v : ℕ} {d : ℤ},
  (∀ (j : J) (i : I), MathLab.Recovery.within (M j i) ↑h) →
    MathLab.Recovery.columnLimit s A M u →
      MathLab.Recovery.rowLimit s A M v →
        u + h + v < s.card →
          ∀ {z : K},
            Module.finrank K
                  ↥(MathLab.Recovery.fiber s (MathLab.Recovery.observed A)
                      (MathLab.Recovery.bias I J h) z d) =
                Fintype.card I →
              ∀ (y : K),
                MathLab.Recovery.fiber s (MathLab.Recovery.observed A)
                    (MathLab.Recovery.bias I J h) y d =
                  MathLab.Recovery.graph M y
```

Local references include [`MathLab.Recovery.within`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L35), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.Machine`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L15), [`MathLab.Recovery.bias`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L18), [`MathLab.Recovery.graph`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L30), [`MathLab.Recovery.Table`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L35), [`MathLab.Recovery.observed`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L37), [`MathLab.Recovery.columnLimit`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L79), [`MathLab.Recovery.rowLimit`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L82).

## 32. [`MathLab.Recovery.Six.exercise`](../../projects/damaged-readings/MathLab/RecoverSix.lean#L55)

```lean
(∀ a ∈ MathLab.Recovery.Six.sites,
    MathLab.Recovery.observed MathLab.Recovery.Six.recorded a ≠
        MathLab.Recovery.graph MathLab.Recovery.Six.device a ∧
      Module.finrank ℚ ↥(MathLab.Recovery.observed MathLab.Recovery.Six.recorded a) = 3) ∧
  (∀ (y : ℚ),
      MathLab.Recovery.fiber MathLab.Recovery.Six.sites
          (MathLab.Recovery.observed MathLab.Recovery.Six.recorded)
          (MathLab.Recovery.bias (Fin 3) (Fin 3) 1) y 2 =
        MathLab.Recovery.graph MathLab.Recovery.Six.device y) ∧
    ∀ (d : ℤ) (z : ℚ),
      Module.finrank ℚ
            ↥(MathLab.Recovery.fiber MathLab.Recovery.Six.sites
                (MathLab.Recovery.observed MathLab.Recovery.Six.recorded)
                (MathLab.Recovery.bias (Fin 3) (Fin 3) 1) z d) =
          3 →
        ∀ (y : ℚ),
          MathLab.Recovery.fiber MathLab.Recovery.Six.sites
              (MathLab.Recovery.observed MathLab.Recovery.Six.recorded)
              (MathLab.Recovery.bias (Fin 3) (Fin 3) 1) y d =
            MathLab.Recovery.graph MathLab.Recovery.Six.device y
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.bias`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L18), [`MathLab.Recovery.graph`](../../projects/damaged-readings/MathLab/RecoverGraph.lean#L30), [`MathLab.Recovery.Six.sites`](../../projects/damaged-readings/MathLab/RecoverSix.lean#L14), [`MathLab.Recovery.Six.device`](../../projects/damaged-readings/MathLab/RecoverSix.lean#L20), [`MathLab.Recovery.Six.recorded`](../../projects/damaged-readings/MathLab/RecoverSix.lean#L23), [`MathLab.Recovery.observed`](../../projects/damaged-readings/MathLab/RecoverTable.lean#L37).

## 33. [`MathLab.Recovery.Motion.increase`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L101)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] (A : MathLab.Recovery.Motion K I) (s : Finset K)
  (y : K) (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (d : ℤ),
  Module.finrank K ↥(A.step s W r y d) + Module.finrank K ↥(A.joint s W r (d - 1)) =
    Module.finrank K ↥(A.joint s W r d)
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.joint`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L28), [`MathLab.Recovery.Motion.step`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L34).

## 34. [`MathLab.Recovery.Motion.constant`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L76)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] (A : MathLab.Recovery.Motion K I) (y z : K),
  Module.finrank K ↥(A.plane y) = Module.finrank K ↥(A.plane z)
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25).

## 35. [`MathLab.Recovery.Motion.at_height`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L58)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] (A : MathLab.Recovery.Motion K I)
  {r : I → ℤ} {d : ℤ} {y : K}, A.probe r d y = A.plane y → A.height r = A.deficit r d
```

Local references include [`MathLab.Recovery.Motion.deficit`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L18), [`MathLab.Recovery.Motion.height`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L22), [`MathLab.Recovery.Motion.probe`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L18), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25).

## 36. [`MathLab.Recovery.Motion.outlay`](../../projects/damaged-readings/MathLab/RecoverCharge.lean#L48)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] (A : MathLab.Recovery.Motion K I) (s : Finset K)
  (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (d : ℤ),
  Module.finrank K ↥(A.parts r d) ≤ Module.finrank K ↥(A.joint s W r d) + A.errors s W
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.Motion.errors`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L71), [`MathLab.Recovery.Motion.parts`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L16), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.joint`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L28).

## 37. [`MathLab.Recovery.Motion.full_charge`](../../projects/damaged-readings/MathLab/RecoverCharge.lean#L59)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] (A : MathLab.Recovery.Motion K I) {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {r : I → ℤ} {d : ℤ},
  (∀ a ∈ s, A.plane a ≤ A.read (s.erase a) W r a d) →
    Module.finrank K ↥(A.parts r d) = Module.finrank K ↥(A.joint s W r d) + A.errors s W
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.Motion.errors`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L71), [`MathLab.Recovery.Motion.parts`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L16), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25), [`MathLab.Recovery.Motion.joint`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L28), [`MathLab.Recovery.Motion.read`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L31).

## 38. [`MathLab.Recovery.Motion.lower`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L64)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] (A : MathLab.Recovery.Motion K I)
  (r : I → ℤ) (d : ℤ), A.deficit r d ≤ A.height r
```

Local references include [`MathLab.Recovery.Motion.deficit`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L18), [`MathLab.Recovery.Motion.height`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L22), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16).

## 39. [`MathLab.Recovery.best_value`](../../projects/damaged-readings/MathLab/RecoverOptimal.lean#L29)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] (s : Finset K)
  (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (d : ℤ) (y : K),
  (MathLab.Recovery.best s W r d).plane y = MathLab.Recovery.fiber s W r y d
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25), [`MathLab.Recovery.best`](../../projects/damaged-readings/MathLab/RecoverRealize.lean#L36).

## 40. [`MathLab.Recovery.exact_price`](../../projects/damaged-readings/MathLab/RecoverOptimal.lean#L40)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] (s : Finset K)
  (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (d : ℤ),
  (MathLab.Recovery.best s W r d).price s W r =
    ↑(MathLab.Recovery.best s W r d).rank * (d + 1) -
      ↑(Module.finrank K ↥(MathLab.Recovery.fits s W r d))
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.fits`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L67), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.best`](../../projects/damaged-readings/MathLab/RecoverRealize.lean#L36).

## 41. [`MathLab.Recovery.optimal`](../../projects/damaged-readings/MathLab/RecoverOptimal.lean#L57)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {r : I → ℤ} {d : ℤ} (A : MathLab.Recovery.Motion K I),
  A.rank = (MathLab.Recovery.best s W r d).rank →
    (MathLab.Recovery.best s W r d).price s W r ≤ A.price s W r
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.best`](../../projects/damaged-readings/MathLab/RecoverRealize.lean#L36).

## 42. [`MathLab.Recovery.margin`](../../projects/damaged-readings/MathLab/RecoverMargin.lean#L50)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {r : I → ℤ} {u d : ℤ} {y : K}
  (A : MathLab.Recovery.Motion K I) (n : ℕ),
  u + ↑n = d + 1 →
    A.rank = (MathLab.Recovery.best s W r d).rank →
      (∀ (e : ℤ),
          u ≤ e →
            e ≤ d → MathLab.Recovery.fiber s W r y e = MathLab.Recovery.fiber s W r y d) →
        (MathLab.Recovery.best s W r d).price s W r +
            ↑n * ↑(MathLab.Recovery.missing (MathLab.Recovery.fiber s W r y d) (A.plane y)) ≤
          A.price s W r
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.missing`](../../projects/damaged-readings/MathLab/RecoverContract.lean#L16), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25), [`MathLab.Recovery.best`](../../projects/damaged-readings/MathLab/RecoverRealize.lean#L36).

## 43. [`MathLab.Recovery.unique_motion`](../../projects/damaged-readings/MathLab/RecoverRigid.lean#L61)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {r : I → ℤ} {d : ℤ} (A : MathLab.Recovery.Motion K I),
  A.rank = (MathLab.Recovery.best s W r d).rank →
    A.price s W r ≤ (MathLab.Recovery.best s W r d).price s W r →
      A = MathLab.Recovery.best s W r d
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.best`](../../projects/damaged-readings/MathLab/RecoverRealize.lean#L36).

## 44. [`MathLab.Recovery.jump_bound`](../../projects/damaged-readings/MathLab/RecoverJump.lean#L18)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] (A : MathLab.Recovery.Motion K I)
  (s : Finset K) (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (d : ℤ) (y z : K),
  MathLab.Recovery.floorPrice s W r d A.rank +
        ↑(MathLab.Recovery.missing (MathLab.Recovery.fiber s W r y (d - 1)) (A.plane y)) +
      ↑(MathLab.Recovery.missing (A.plane z) (MathLab.Recovery.fiber s W r z d)) ≤
    A.price s W r
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.missing`](../../projects/damaged-readings/MathLab/RecoverContract.lean#L16), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.floorPrice`](../../projects/damaged-readings/MathLab/RecoverJump.lean#L15), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25).

## 45. [`MathLab.Recovery.possible_iff`](../../projects/damaged-readings/MathLab/RecoverJump.lean#L68)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {r : I → ℤ} {d : ℤ} {y : K}
  {P : MathLab.Recovery.Space K I},
  y ∉ s →
    ((∃ A, A.plane y = P ∧ A.price s W r = MathLab.Recovery.floorPrice s W r d A.rank) ↔
      MathLab.Recovery.fiber s W r y (d - 1) ≤ P ∧ P ≤ MathLab.Recovery.fiber s W r y d)
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.floorPrice`](../../projects/damaged-readings/MathLab/RecoverJump.lean#L15), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25).

## 46. [`MathLab.Recovery.Motion.large`](../../projects/damaged-readings/MathLab/RecoverLarge.lean#L37)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] (A : MathLab.Recovery.Motion K I)
  (s : Finset K) (W : MathLab.Recovery.Reports K I) (r : I → ℤ),
  ∃ b,
    ∀ (e : ℤ),
      b ≤ e → A.price s W r = ↑A.rank * (e + 1) - ↑(Module.finrank K ↥(A.joint s W r e))
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.joint`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L28).

## 47. [`MathLab.Recovery.Motion.extended_plane`](../../projects/damaged-readings/MathLab/RecoverAddValue.lean#L61)

```lean
∀ {K I : Type} [inst : Field K] {y : K} {f : MathLab.Recovery.Curve K I}
  {A : MathLab.Recovery.Motion K I},
  (MathLab.Recovery.atPoint y) f ∉ A.plane y →
    (A.extend f).plane y =
      MathLab.Recovery.withLine (A.plane y) ((MathLab.Recovery.atPoint y) f)
```

Local references include [`MathLab.Recovery.Motion.extend`](../../projects/damaged-readings/MathLab/RecoverAdd.lean#L26), [`MathLab.Recovery.withLine`](../../projects/damaged-readings/MathLab/RecoverAddValue.lean#L14), [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.atPoint`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L26), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25).

## 48. [`MathLab.Recovery.increment_bound`](../../projects/damaged-readings/MathLab/RecoverIncrement.lean#L16)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {f : MathLab.Recovery.Curve K I}
  {r : I → ℤ} {d : ℤ} {A B : MathLab.Recovery.Motion K I} {W : MathLab.Recovery.Reports K I}
  {s : Finset K},
  A.vectors ≤ B.vectors →
    B.rank = A.rank + 1 →
      f ∈ B.vectors →
        f ∉ A.vectors → f ∈ MathLab.Recovery.fits s W r d → B.price s W r ≤ A.price s W r + d
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.fits`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L67), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.vectors`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L17).

## 49. [`MathLab.Recovery.no_extension`](../../projects/damaged-readings/MathLab/RecoverIncrement.lean#L35)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] {A B : MathLab.Recovery.Motion K I},
  A.vectors ≤ B.vectors → A.rank = B.rank → A.vectors = B.vectors
```

Local references include [`MathLab.Recovery.Curve`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L24), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.vectors`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L17).

## 50. [`MathLab.Recovery.lower_area`](../../projects/damaged-readings/MathLab/RecoverArea.lean#L55)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {r : I → ℤ} {m : ℕ},
  MathLab.Recovery.covers r m →
    ∀ (A : MathLab.Recovery.Motion K I) (s : Finset K) (W : MathLab.Recovery.Reports K I)
      (y : K), MathLab.Recovery.area s W r m y (A.plane y) ≤ A.price s W r
```

Local references include [`MathLab.Recovery.area`](../../projects/damaged-readings/MathLab/RecoverArea.lean#L35), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25), [`MathLab.Recovery.covers`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L15).

## 51. [`MathLab.Recovery.forced_optimum`](../../projects/damaged-readings/MathLab/RecoverForced.lean#L63)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {r : I → ℤ} {m : ℕ},
  MathLab.Recovery.covers r m →
    ∀ (s : Finset K) (W : MathLab.Recovery.Reports K I) (y : K)
      (P : MathLab.Recovery.Space K I),
      (∃ A, A.plane y = P ∧ A.price s W r = MathLab.Recovery.forced s W r m y P) ∧
        ∀ (B : MathLab.Recovery.Motion K I),
          B.plane y = P → MathLab.Recovery.forced s W r m y P ≤ B.price s W r
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.forced`](../../projects/damaged-readings/MathLab/RecoverForced.lean#L50), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25), [`MathLab.Recovery.covers`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L15).

## 52. [`MathLab.Recovery.generators`](../../projects/damaged-readings/MathLab/RecoverInside.lean#L21)

```lean
∀ {K I : Type} [inst : Field K] {s : Finset K} {W : MathLab.Recovery.Reports K I} {r : I → ℤ}
  {P : MathLab.Recovery.Space K I} {y : K} {d : ℤ},
  MathLab.Recovery.inside s W r y P d =
    Submodule.span K (↑P ∩ MathLab.Recovery.offered s W r y d)
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.offered`](../../projects/damaged-readings/MathLab/RecoverErrors.lean#L83), [`MathLab.Recovery.inside`](../../projects/damaged-readings/MathLab/RecoverInside.lean#L17).

## 53. [`MathLab.Recovery.add_direction`](../../projects/damaged-readings/MathLab/RecoverClimb.lean#L18)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {r : I → ℤ} {d : ℤ} {y : K} {x : I → K}
  {A : MathLab.Recovery.Motion K I},
  x ∉ A.plane y →
    x ∈ MathLab.Recovery.offered s W r y d →
      ∃ B,
        B.plane y = MathLab.Recovery.withLine (A.plane y) x ∧
          B.rank = A.rank + 1 ∧ B.price s W r ≤ A.price s W r + d
```

Local references include [`MathLab.Recovery.withLine`](../../projects/damaged-readings/MathLab/RecoverAddValue.lean#L14), [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.offered`](../../projects/damaged-readings/MathLab/RecoverErrors.lean#L83), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25).

## 54. [`MathLab.Recovery.climb`](../../projects/damaged-readings/MathLab/RecoverClimb.lean#L48)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {r : I → ℤ} {d : ℤ} {P : MathLab.Recovery.Space K I}
  {y : K} {k : ℕ} {A : MathLab.Recovery.Motion K I},
  MathLab.Recovery.inside s W r y P d = P →
    A.plane y ≤ P →
      A.rank ≤ k →
        k ≤ Module.finrank K ↥P →
          ∃ B,
            A.plane y ≤ B.plane y ∧
              B.plane y ≤ P ∧
                B.rank = k ∧ B.price s W r - ↑k * d ≤ A.price s W r - ↑A.rank * d
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.inside`](../../projects/damaged-readings/MathLab/RecoverInside.lean#L17), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25).

## 55. [`MathLab.Recovery.every_rank`](../../projects/damaged-readings/MathLab/RecoverEvery.lean#L48)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {r : I → ℤ} {d : ℤ} {P : MathLab.Recovery.Space K I}
  {y : K} {k : ℕ},
  MathLab.Recovery.inside s W r y P d = P →
    MathLab.Recovery.fiber s W r y (d - 1) ≤ P →
      Module.finrank K ↥(MathLab.Recovery.fiber s W r y (d - 1)) ≤ k →
        k ≤ Module.finrank K ↥P →
          ∃ B,
            B.plane y ≤ P ∧
              B.rank = k ∧ B.price s W r = MathLab.Recovery.floorPrice s W r d B.rank
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.inside`](../../projects/damaged-readings/MathLab/RecoverInside.lean#L17), [`MathLab.Recovery.floorPrice`](../../projects/damaged-readings/MathLab/RecoverJump.lean#L15), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25).

## 56. [`MathLab.Recovery.all_optima`](../../projects/damaged-readings/MathLab/RecoverEvery.lean#L60)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] (s : Finset K)
  (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (d : ℤ) (y : K)
  (P : MathLab.Recovery.Space K I),
  (∃ A, A.plane y = P ∧ A.price s W r = MathLab.Recovery.floorPrice s W r d A.rank) ↔
    MathLab.Recovery.fiber s W r y (d - 1) ≤ P ∧ MathLab.Recovery.inside s W r y P d = P
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.inside`](../../projects/damaged-readings/MathLab/RecoverInside.lean#L17), [`MathLab.Recovery.floorPrice`](../../projects/damaged-readings/MathLab/RecoverJump.lean#L15), [`MathLab.Recovery.Motion.rank`](../../projects/damaged-readings/MathLab/RecoverLimit.lean#L20), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25).

## 57. [`MathLab.Recovery.alternative`](../../projects/damaged-readings/MathLab/RecoverTies.lean#L61)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {s : Finset K}
  {W : MathLab.Recovery.Reports K I} {r : I → ℤ} {d : ℤ} {y : K} {k : ℕ},
  Module.finrank K ↥(MathLab.Recovery.fiber s W r y (d - 1)) < k →
    k < Module.finrank K ↥(MathLab.Recovery.fiber s W r y d) →
      ∀ {A : MathLab.Recovery.Motion K I},
        MathLab.Recovery.wins s W r k A →
          ∃ B, MathLab.Recovery.wins s W r k B ∧ B.plane y ≠ A.plane y
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25), [`MathLab.Recovery.wins`](../../projects/damaged-readings/MathLab/RecoverTies.lean#L16).

## 58. [`MathLab.Recovery.winner`](../../projects/damaged-readings/MathLab/RecoverTies.lean#L53)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {k : ℕ} (s : Finset K)
  (W : MathLab.Recovery.Reports K I) (r : I → ℤ),
  k ≤ Fintype.card I → ∃ A, MathLab.Recovery.wins s W r k A
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.wins`](../../projects/damaged-readings/MathLab/RecoverTies.lean#L16).

## 59. [`MathLab.Recovery.dichotomy`](../../projects/damaged-readings/MathLab/RecoverDichotomy.lean#L34)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {k : ℕ} (s : Finset K)
  (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (y : K),
  k ≤ Fintype.card I →
    ((∃ d, Module.finrank K ↥(MathLab.Recovery.fiber s W r y d) = k) ↔
      ∃! A, MathLab.Recovery.wins s W r k A)
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.wins`](../../projects/damaged-readings/MathLab/RecoverTies.lean#L16).

## 60. [`MathLab.Recovery.optimal_places`](../../projects/damaged-readings/MathLab/RecoverDichotomy.lean#L45)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {d : ℤ} {k : ℕ} (s : Finset K)
  (W : MathLab.Recovery.Reports K I) (r : I → ℤ) (y : K),
  Module.finrank K ↥(MathLab.Recovery.fiber s W r y (d - 1)) ≤ k →
    k ≤ Module.finrank K ↥(MathLab.Recovery.fiber s W r y d) →
      ∀ (P : MathLab.Recovery.Space K I),
        Module.finrank K ↥P = k →
          ((∃ A, A.plane y = P ∧ MathLab.Recovery.wins s W r k A) ↔
            MathLab.Recovery.fiber s W r y (d - 1) ≤ P ∧
              MathLab.Recovery.inside s W r y P d = P)
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.fiber`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L104), [`MathLab.Recovery.inside`](../../projects/damaged-readings/MathLab/RecoverInside.lean#L17), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25), [`MathLab.Recovery.wins`](../../projects/damaged-readings/MathLab/RecoverTies.lean#L16).

## 61. [`MathLab.Recovery.limit_invoice`](../../projects/damaged-readings/MathLab/RecoverSpectrum.lean#L25)

```lean
∀ {K I : Type} [inst : Field K] [inst_1 : Fintype I] {r : I → ℤ} {m : ℕ},
  MathLab.Recovery.covers r m →
    ∀ (A : MathLab.Recovery.Motion K I) (s : Finset K) (W : MathLab.Recovery.Reports K I)
      (y : K) (t : ℕ), MathLab.Recovery.invoice s W r m y (A.plane y) t ≤ A.price s W r
```

Local references include [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.Motion.price`](../../projects/damaged-readings/MathLab/RecoverHeight.lean#L73), [`MathLab.Recovery.Motion`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L16), [`MathLab.Recovery.Motion.plane`](../../projects/damaged-readings/MathLab/RecoverMotion.lean#L25), [`MathLab.Recovery.invoice`](../../projects/damaged-readings/MathLab/RecoverSpectrum.lean#L21), [`MathLab.Recovery.covers`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L15).

## 62. [`MathLab.Recovery.invoice_optimal`](../../projects/damaged-readings/MathLab/RecoverSpectrum.lean#L76)

```lean
∀ {K I : Type} [inst : Field K] [Fintype I] {r : I → ℤ} {m : ℕ},
  MathLab.Recovery.covers r m →
    ∀ (s : Finset K) (W : MathLab.Recovery.Reports K I) (y : K)
      (P : MathLab.Recovery.Space K I),
      MathLab.Recovery.forced s W r m y P =
        MathLab.Recovery.invoice s W r m y P (MathLab.Recovery.width s m)
```

Local references include [`MathLab.Recovery.Space`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L22), [`MathLab.Recovery.Reports`](../../projects/damaged-readings/MathLab/RecoverBase.lean#L23), [`MathLab.Recovery.forced`](../../projects/damaged-readings/MathLab/RecoverForced.lean#L50), [`MathLab.Recovery.invoice`](../../projects/damaged-readings/MathLab/RecoverSpectrum.lean#L21), [`MathLab.Recovery.covers`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L15), [`MathLab.Recovery.width`](../../projects/damaged-readings/MathLab/RecoverTotals.lean#L24).

## 63. [`MathLab.Recovery.Two.prices`](../../projects/damaged-readings/MathLab/RecoverTwo.lean#L75)

```lean
MathLab.Recovery.forced MathLab.Recovery.Two.sites MathLab.Recovery.Two.reports 0 0 0
      MathLab.Recovery.Two.diagonalLine =
    2 ∧
  MathLab.Recovery.forced MathLab.Recovery.Two.sites MathLab.Recovery.Two.reports 0 0 2
      MathLab.Recovery.Two.diagonalLine =
    1
```

Local references include [`MathLab.Recovery.forced`](../../projects/damaged-readings/MathLab/RecoverForced.lean#L50), [`MathLab.Recovery.Two.sites`](../../projects/damaged-readings/MathLab/RecoverTwo.lean#L31), [`MathLab.Recovery.Two.reports`](../../projects/damaged-readings/MathLab/RecoverTwo.lean#L33), [`MathLab.Recovery.Two.diagonalLine`](../../projects/damaged-readings/MathLab/RecoverTwo.lean#L34).
