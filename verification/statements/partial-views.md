# Statements in partial-views

[Project](../../projects/partial-views/) · [All statements](README.md) · [How to check](../../VERIFICATION.md)

Lean reported these 51 types after importing `Proof`. The theorem names link to their declarations. A short name can stand for a long proposition. Follow the definition links for the full quantifiers and assumptions. Lean’s display omits some implicit arguments.

## 1. [`Proof.measurementBound`](../../projects/partial-views/Proof.lean#L20)

```lean
Questions.MeasurementBound
```

Local references include [`Questions.MeasurementBound`](../../projects/partial-views/Questions.lean#L23).

<details>
<summary>Read the definition in the question file</summary>

```lean
def MeasurementBound : Prop :=
  ∀ (I A : Type) [Fintype I] [Fintype A] (R : I → Type) [∀ i, Fintype (R i)]
    (op : A → A → A) (v : ∀ i, R i → R i → R i) (f : ∀ i, A → R i),
    Latin op → (∀ i, Latin (v i)) → (∀ i x y, f i (op x y) = v i (f i x) (f i y)) →
    ∀ (x : A) (b : I → ℝ), (∀ i, 0 ≤ b i) →
      ∃ C : ℝ, ∀ n : ℕ, 0 < n →
        (∀ s : Finset (Fin n → A), Fits f b s → Real.log s.card ≤ n*C) ∧
        ∃ t : Fin n → Finset A, (∀ j, x ∈ t j) ∧
          (∀ j k, j ≤ k → t k ⊆ t j) ∧ Fits f b (Fintype.piFinset t) ∧
          n*C ≤ Real.log (Fintype.piFinset t).card + Real.log (Fintype.card A) ∧
          (1 < Fintype.card A →
            n*C < Real.log (Fintype.piFinset t).card + Real.log (Fintype.card A))
```

</details>

## 2. [`Proof.sharp`](../../projects/partial-views/Proof.lean#L29)

```lean
Questions.Sharp
```

Local references include [`Questions.Sharp`](../../projects/partial-views/Questions.lean#L39).

<details>
<summary>Read the definition in the question file</summary>

```lean
def Sharp : Prop :=
  ∀ (m n : ℕ), 0 < n → ∀ w : ℝ, 0 ≤ w → w < 1 →
    let f := fun i : Fin m => fun x : Fin m → Bool => x i
    let L := Real.log (Fintype.card (Fin m → Bool))
    ∃ b C : ℝ, 0 ≤ b ∧ w*L ≤ n*C ∧
      (∀ s : Finset (Fin n → Fin m → Bool), Fits f (fun _ => b) s → s.card = 1) ∧
      (∀ k : ℕ, ∃ s : Finset (Fin k → Fin m → Bool),
        Fits f (fun _ => b) s ∧ k*C ≤ Real.log s.card + L)
```

</details>

## 3. [`MathLab.FiniteInfo.Compatible.optimal`](../../projects/partial-views/MathLab/InfoOptimal.lean#L49)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} {c : I → ℝ} [Nonempty A],
  MathLab.FiniteInfo.Compatible f op v →
    (∀ (i : I), 0 ≤ c i) →
      ∃ s,
        ∃ (hs : MathLab.FiniteInfo.Square op s),
          MathLab.FiniteInfo.score f c (MathLab.FiniteInfo.Law.uniform s ⋯) =
              MathLab.FiniteInfo.countScore f c s ∧
            (∀ (q : MathLab.FiniteInfo.Law A),
                MathLab.FiniteInfo.score f c q ≤ MathLab.FiniteInfo.countScore f c s) ∧
              ∀ (t : Finset A),
                t.Nonempty →
                  MathLab.FiniteInfo.countScore f c t ≤ MathLab.FiniteInfo.countScore f c s
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.score`](../../projects/partial-views/MathLab/InfoScore.lean#L16), [`MathLab.FiniteInfo.countScore`](../../projects/partial-views/MathLab/InfoScore.lean#L20), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36), [`MathLab.FiniteInfo.Square`](../../projects/partial-views/MathLab/InfoSquare.lean#L18), [`MathLab.FiniteInfo.Square.ne`](../../projects/partial-views/MathLab/InfoSquare.lean#L19), [`MathLab.FiniteInfo.Law.uniform`](../../projects/partial-views/MathLab/InfoUniform.lean#L51).

## 4. [`MathLab.FiniteInfo.Compatible.test_sets`](../../projects/partial-views/MathLab/InfoOptimal.lean#L73)

```lean
∀ {A I : Type} [Fintype A] [inst : Fintype I] {R : I → Type} [(i : I) → Fintype (R i)]
  {f : (i : I) → A → R i} {op : A → A → A} {v : (i : I) → R i → R i → R i} {c : I → ℝ}
  [Nonempty A],
  MathLab.FiniteInfo.Compatible f op v →
    (∀ (i : I), 0 ≤ c i) →
      ∀ (d : ℝ),
        (∀ (s : Finset A), s.Nonempty → MathLab.FiniteInfo.countScore f c s ≤ d) ↔
          ∀ (s : Finset A),
            MathLab.FiniteInfo.Square op s → MathLab.FiniteInfo.countScore f c s ≤ d
```

Local references include [`MathLab.FiniteInfo.countScore`](../../projects/partial-views/MathLab/InfoScore.lean#L20), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36), [`MathLab.FiniteInfo.Square`](../../projects/partial-views/MathLab/InfoSquare.lean#L18).

## 5. [`MathLab.FiniteInfo.Compatible.functional_iff`](../../projects/partial-views/MathLab/InfoEquality.lean#L57)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {c : I → ℝ} {op : A → A → A}
  {v : (i : I) → R i → R i → R i},
  MathLab.FiniteInfo.Compatible f op v →
    (∀ (i : I), 0 ≤ c i) →
      ∀ (a : A) (q : (i : I) → MathLab.FiniteInfo.Law (R i)),
        ∑ x, MathLab.FiniteInfo.factor f c q x =
            Real.exp (MathLab.FiniteInfo.countScore f c (MathLab.FiniteInfo.block f c a)) ↔
          ∃ p, MathLab.FiniteInfo.Best f c p ∧ ∀ (i : I), 0 < c i → p.map (f i) = q i
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Law.map`](../../projects/partial-views/MathLab/InfoBase.lean#L48), [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.factor`](../../projects/partial-views/MathLab/InfoFunctional.lean#L18), [`MathLab.FiniteInfo.Best`](../../projects/partial-views/MathLab/InfoPrices.lean#L15), [`MathLab.FiniteInfo.countScore`](../../projects/partial-views/MathLab/InfoScore.lean#L20), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36).

## 6. [`MathLab.FiniteInfo.Compatible.attain`](../../projects/partial-views/MathLab/InfoEquality.lean#L22)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {c : I → ℝ} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} (k : MathLab.FiniteInfo.Compatible f op v)
  (hc : ∀ (i : I), 0 ≤ c i) (a : A),
  let s := MathLab.FiniteInfo.block f c a;
  have p := MathLab.FiniteInfo.Law.uniform s ⋯;
  ∑ x, MathLab.FiniteInfo.factor f c (fun i => p.map (f i)) x =
    Real.exp (MathLab.FiniteInfo.countScore f c s)
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Law.map`](../../projects/partial-views/MathLab/InfoBase.lean#L48), [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.Compatible.block_square`](../../projects/partial-views/MathLab/InfoBlocks.lean#L107), [`MathLab.FiniteInfo.factor`](../../projects/partial-views/MathLab/InfoFunctional.lean#L18), [`MathLab.FiniteInfo.countScore`](../../projects/partial-views/MathLab/InfoScore.lean#L20), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36), [`MathLab.FiniteInfo.Square.ne`](../../projects/partial-views/MathLab/InfoSquare.lean#L19), [`MathLab.FiniteInfo.Law.uniform`](../../projects/partial-views/MathLab/InfoUniform.lean#L51).

## 7. [`MathLab.FiniteInfo.Compatible.block_best`](../../projects/partial-views/MathLab/InfoBlocks.lean#L114)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} {c : I → ℝ},
  MathLab.FiniteInfo.Compatible f op v →
    (∀ (i : I), 0 ≤ c i) →
      ∀ (x : A) (q : MathLab.FiniteInfo.Law A),
        MathLab.FiniteInfo.score f c q ≤
          MathLab.FiniteInfo.countScore f c (MathLab.FiniteInfo.block f c x)
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.score`](../../projects/partial-views/MathLab/InfoScore.lean#L16), [`MathLab.FiniteInfo.countScore`](../../projects/partial-views/MathLab/InfoScore.lean#L20), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36).

## 8. [`MathLab.FiniteInfo.Compatible.eq_block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L72)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} {c : I → ℝ} {x y : A},
  MathLab.FiniteInfo.Compatible f op v →
    (∀ (i : I), 0 ≤ c i) →
      y ∈ MathLab.FiniteInfo.block f c x →
        MathLab.FiniteInfo.block f c y = MathLab.FiniteInfo.block f c x
```

Local references include [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36).

## 9. [`MathLab.FiniteInfo.Compatible.congr`](../../projects/partial-views/MathLab/InfoBlocks.lean#L123)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} {c : I → ℝ} {x y : A},
  MathLab.FiniteInfo.Compatible f op v →
    (∀ (i : I), 0 ≤ c i) →
      ∀ {x' y' : A},
        x' ∈ MathLab.FiniteInfo.block f c x →
          y' ∈ MathLab.FiniteInfo.block f c y →
            op x' y' ∈ MathLab.FiniteInfo.block f c (op x y)
```

Local references include [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36).

## 10. [`MathLab.FiniteInfo.Compatible.refine`](../../projects/partial-views/MathLab/InfoBlocks.lean#L78)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} {c d : I → ℝ},
  MathLab.FiniteInfo.Compatible f op v →
    (∀ (i : I), 0 ≤ c i) →
      (∀ (i : I), c i ≤ d i) →
        ∀ (x : A), MathLab.FiniteInfo.block f d x ⊆ MathLab.FiniteInfo.block f c x
```

Local references include [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36).

## 11. [`MathLab.FiniteInfo.Compatible.half`](../../projects/partial-views/MathLab/InfoBlocks.lean#L141)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} {c d : I → ℝ},
  MathLab.FiniteInfo.Compatible f op v →
    (∀ (i : I), 0 ≤ c i) →
      (∀ (i : I), c i ≤ d i) →
        ∀ (x : A),
          MathLab.FiniteInfo.block f d x ⊂ MathLab.FiniteInfo.block f c x →
            2 * (MathLab.FiniteInfo.block f d x).card ≤ (MathLab.FiniteInfo.block f c x).card
```

Local references include [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36).

## 12. [`MathLab.FiniteInfo.Thin.equal_mass`](../../projects/partial-views/MathLab/InfoThin.lean#L106)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} {c d : I → ℝ} {p q : MathLab.FiniteInfo.Law A} {x y : A},
  MathLab.FiniteInfo.Thin f d q →
    MathLab.FiniteInfo.Compatible f op v →
      (∀ (i : I), 0 ≤ c i) →
        (∀ (i : I), c i ≤ d i) →
          MathLab.FiniteInfo.Best f c p → x ∈ q.supp → y ∈ q.supp → p.mass x = p.mass y
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Law.mass`](../../projects/partial-views/MathLab/InfoBase.lean#L18), [`MathLab.FiniteInfo.Best`](../../projects/partial-views/MathLab/InfoPrices.lean#L15), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36), [`MathLab.FiniteInfo.Thin`](../../projects/partial-views/MathLab/InfoThin.lean#L15), [`MathLab.FiniteInfo.Law.supp`](../../projects/partial-views/MathLab/InfoUniform.lean#L15).

## 13. [`MathLab.FiniteInfo.Compatible.crossing`](../../projects/partial-views/MathLab/InfoStrict.lean#L59)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} {c d : I → ℝ},
  MathLab.FiniteInfo.Compatible f op v →
    (∀ (i : I), 0 ≤ c i) →
      (∀ (i : I), c i ≤ d i) →
        (∀ (i : I), 0 < d i → c i < d i) →
          ∀ (x : A), MathLab.FiniteInfo.block f d x ⊆ MathLab.FiniteInfo.inner f c x
```

Local references include [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36), [`MathLab.FiniteInfo.inner`](../../projects/partial-views/MathLab/InfoThin.lean#L20).

## 14. [`MathLab.FiniteInfo.Compatible.unique_at`](../../projects/partial-views/MathLab/InfoStrict.lean#L78)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} {c : I → ℝ} {p : MathLab.FiniteInfo.Law A} {x : A}
  (k : MathLab.FiniteInfo.Compatible f op v) (hc : ∀ (i : I), 0 ≤ c i),
  MathLab.FiniteInfo.inner f c x = MathLab.FiniteInfo.block f c x →
    MathLab.FiniteInfo.Best f c p →
      x ∈ p.supp → p = MathLab.FiniteInfo.Law.uniform (MathLab.FiniteInfo.block f c x) ⋯
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.Compatible.block_square`](../../projects/partial-views/MathLab/InfoBlocks.lean#L107), [`MathLab.FiniteInfo.Best`](../../projects/partial-views/MathLab/InfoPrices.lean#L15), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36), [`MathLab.FiniteInfo.Square.ne`](../../projects/partial-views/MathLab/InfoSquare.lean#L19), [`MathLab.FiniteInfo.inner`](../../projects/partial-views/MathLab/InfoThin.lean#L20), [`MathLab.FiniteInfo.Law.supp`](../../projects/partial-views/MathLab/InfoUniform.lean#L15), [`MathLab.FiniteInfo.Law.uniform`](../../projects/partial-views/MathLab/InfoUniform.lean#L51).

## 15. [`MathLab.FiniteInfo.Compatible.ties_ray`](../../projects/partial-views/MathLab/InfoScale.lean#L46)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i},
  MathLab.FiniteInfo.Compatible f op v →
    ∀ (x : A) (w : I → ℝ),
      (∀ (i : I), 0 ≤ w i) →
        ∀ (t : ℕ → ℝ),
          (∀ (j : ℕ), 0 ≤ t j) →
            StrictMono t →
              ∀ (n : ℕ),
                (∀ j < n,
                    MathLab.FiniteInfo.inner f (fun i => t j * w i) x ≠
                      MathLab.FiniteInfo.block f (fun i => t j * w i) x) →
                  2 ^ n ≤ Fintype.card A
```

Local references include [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36), [`MathLab.FiniteInfo.inner`](../../projects/partial-views/MathLab/InfoThin.lean#L20).

## 16. [`MathLab.FiniteInfo.Groups.normal`](../../projects/partial-views/MathLab/InfoNormal.lean#L41)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] [inst_2 : Group A] {R : I → Type}
  [inst_3 : (i : I) → Fintype (R i)] [inst_4 : (i : I) → Group (R i)] (f : (i : I) → A →* R i)
  {c : I → ℝ} (hc : ∀ (i : I), 0 ≤ c i), (MathLab.FiniteInfo.Groups.core f hc).Normal
```

Local references include [`MathLab.FiniteInfo.Groups.core`](../../projects/partial-views/MathLab/InfoNormal.lean#L18).

## 17. [`MathLab.FiniteInfo.Groups.antitone`](../../projects/partial-views/MathLab/InfoNormal.lean#L49)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] [inst_2 : Group A] {R : I → Type}
  [inst_3 : (i : I) → Fintype (R i)] [inst_4 : (i : I) → Group (R i)] (f : (i : I) → A →* R i)
  {c d : I → ℝ} (hc : ∀ (i : I), 0 ≤ c i) (hd : ∀ (i : I), 0 ≤ d i),
  (∀ (i : I), c i ≤ d i) →
    MathLab.FiniteInfo.Groups.core f hd ≤ MathLab.FiniteInfo.Groups.core f hc
```

Local references include [`MathLab.FiniteInfo.Groups.core`](../../projects/partial-views/MathLab/InfoNormal.lean#L18).

## 18. [`MathLab.FiniteInfo.Groups.test_normal`](../../projects/partial-views/MathLab/InfoNormal.lean#L58)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] [inst_2 : Group A] {R : I → Type}
  [inst_3 : (i : I) → Fintype (R i)] [inst_4 : (i : I) → Group (R i)] (f : (i : I) → A →* R i)
  {c : I → ℝ},
  (∀ (i : I), 0 ≤ c i) →
    ∀ (z : ℝ),
      (∀ (p : MathLab.FiniteInfo.Law A), MathLab.FiniteInfo.score (fun i => ⇑(f i)) c p ≤ z) ↔
        ∀ (H : Subgroup A),
          H.Normal →
            MathLab.FiniteInfo.countScore (fun i => ⇑(f i)) c
                (MathLab.FiniteInfo.Groups.letters H) ≤
              z
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Groups.letters`](../../projects/partial-views/MathLab/InfoGroup.lean#L34), [`MathLab.FiniteInfo.score`](../../projects/partial-views/MathLab/InfoScore.lean#L16), [`MathLab.FiniteInfo.countScore`](../../projects/partial-views/MathLab/InfoScore.lean#L20).

## 19. [`MathLab.FiniteInfo.Groups.best_coset`](../../projects/partial-views/MathLab/InfoNormal.lean#L66)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] [inst_2 : Group A] {R : I → Type}
  [inst_3 : (i : I) → Fintype (R i)] [inst_4 : (i : I) → Group (R i)] (f : (i : I) → A →* R i)
  {c d : I → ℝ} (hc : ∀ (i : I), 0 ≤ c i),
  (∀ (i : I), c i ≤ d i) →
    ∀ {p : MathLab.FiniteInfo.Law A},
      MathLab.FiniteInfo.Best (fun i => ⇑(f i)) d p →
        ∀ {x y : A},
          0 < p.mass x → 0 < p.mass y → x⁻¹ * y ∈ MathLab.FiniteInfo.Groups.core f hc
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Law.mass`](../../projects/partial-views/MathLab/InfoBase.lean#L18), [`MathLab.FiniteInfo.Groups.core`](../../projects/partial-views/MathLab/InfoNormal.lean#L18), [`MathLab.FiniteInfo.Best`](../../projects/partial-views/MathLab/InfoPrices.lean#L15).

## 20. [`MathLab.FiniteInfo.triangular_chain`](../../projects/partial-views/MathLab/InfoTriangular.lean#L57)

```lean
∀ {A B I : Type} [inst : Fintype A] [inst_1 : Fintype B] [inst_2 : Fintype I] {R : I → Type}
  [inst_3 : (i : I) → Fintype (R i)] {T : I → Type} [inst_4 : (i : I) → Fintype (T i)]
  (f : (i : I) → A → R i) (g : (i : I) → A → B → T i) (c : I → ℝ),
  (∀ (i : I), 0 ≤ c i) →
    ∀ (p : MathLab.FiniteInfo.Law (A × B)),
      MathLab.FiniteInfo.score (MathLab.FiniteInfo.triangular f g) c p ≤
        MathLab.FiniteInfo.score f c (p.map Prod.fst) +
          ∑ a,
            (p.map Prod.fst).mass a *
              MathLab.FiniteInfo.score (fun i => g i a) c ((p.given Prod.fst a).map Prod.snd)
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Law.mass`](../../projects/partial-views/MathLab/InfoBase.lean#L18), [`MathLab.FiniteInfo.Law.map`](../../projects/partial-views/MathLab/InfoBase.lean#L48), [`MathLab.FiniteInfo.Law.given`](../../projects/partial-views/MathLab/InfoJoint.lean#L51), [`MathLab.FiniteInfo.score`](../../projects/partial-views/MathLab/InfoScore.lean#L16), [`MathLab.FiniteInfo.triangular`](../../projects/partial-views/MathLab/InfoTriangular.lean#L38).

## 21. [`MathLab.FiniteInfo.triangular_bound`](../../projects/partial-views/MathLab/InfoTriangular.lean#L65)

```lean
∀ {A B I : Type} [inst : Fintype A] [inst_1 : Fintype B] [inst_2 : Fintype I] {R : I → Type}
  [inst_3 : (i : I) → Fintype (R i)] {T : I → Type} [inst_4 : (i : I) → Fintype (T i)]
  (f : (i : I) → A → R i) (g : (i : I) → A → B → T i) (c : I → ℝ),
  (∀ (i : I), 0 ≤ c i) →
    ∀ {s t : ℝ},
      (∀ (p : MathLab.FiniteInfo.Law A), MathLab.FiniteInfo.score f c p ≤ s) →
        (∀ (a : A) (p : MathLab.FiniteInfo.Law B),
            MathLab.FiniteInfo.score (fun i => g i a) c p ≤ t) →
          ∀ (q : MathLab.FiniteInfo.Law (A × B)),
            MathLab.FiniteInfo.score (MathLab.FiniteInfo.triangular f g) c q ≤ s + t
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.score`](../../projects/partial-views/MathLab/InfoScore.lean#L16), [`MathLab.FiniteInfo.triangular`](../../projects/partial-views/MathLab/InfoTriangular.lean#L38).

## 22. [`MathLab.FiniteInfo.parallel_best`](../../projects/partial-views/MathLab/InfoTriangular.lean#L81)

```lean
∀ {A B I : Type} [inst : Fintype A] [inst_1 : Fintype B] [inst_2 : Fintype I] {R : I → Type}
  [inst_3 : (i : I) → Fintype (R i)] {T : I → Type} [inst_4 : (i : I) → Fintype (T i)]
  (f : (i : I) → A → R i) {c : I → ℝ} (r : (i : I) → B → T i),
  (∀ (i : I), 0 ≤ c i) →
    ∀ {p : MathLab.FiniteInfo.Law A} {q : MathLab.FiniteInfo.Law B},
      MathLab.FiniteInfo.Best f c p →
        MathLab.FiniteInfo.Best r c q →
          MathLab.FiniteInfo.Best (MathLab.FiniteInfo.parallel f r) c (p.prod q)
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Law.prod`](../../projects/partial-views/MathLab/InfoJoint.lean#L14), [`MathLab.FiniteInfo.Best`](../../projects/partial-views/MathLab/InfoPrices.lean#L15), [`MathLab.FiniteInfo.parallel`](../../projects/partial-views/MathLab/InfoTriangular.lean#L40).

## 23. [`MathLab.FiniteInfo.Compatible.rate_iff`](../../projects/partial-views/MathLab/InfoMenu.lean#L93)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i},
  MathLab.FiniteInfo.Compatible f op v →
    ∀ (x : A) (z : ℝ) {b : I → ℝ},
      (∀ (i : I), 0 ≤ b i) →
        ((∃ p,
            z ≤ p.avg MathLab.FiniteInfo.Menu.rate ∧ MathLab.FiniteInfo.Menu.feasible b p) ↔
          ∀ (c : I → ℝ),
            (∀ (i : I), 0 ≤ c i) →
              z ≤
                MathLab.FiniteInfo.countScore f c (MathLab.FiniteInfo.block f c x) +
                  ∑ i, c i * b i)
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.block`](../../projects/partial-views/MathLab/InfoBlocks.lean#L16), [`MathLab.FiniteInfo.Menu`](../../projects/partial-views/MathLab/InfoMenu.lean#L18), [`MathLab.FiniteInfo.Menu.instFintype`](../../projects/partial-views/MathLab/InfoMenu.lean#L25), [`MathLab.FiniteInfo.Menu.rate`](../../projects/partial-views/MathLab/InfoMenu.lean#L34), [`MathLab.FiniteInfo.Menu.feasible`](../../projects/partial-views/MathLab/InfoMenu.lean#L45), [`MathLab.FiniteInfo.Law.avg`](../../projects/partial-views/MathLab/InfoMinimax.lean#L15), [`MathLab.FiniteInfo.countScore`](../../projects/partial-views/MathLab/InfoScore.lean#L20), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36).

## 24. [`MathLab.FiniteInfo.Compatible.dominate`](../../projects/partial-views/MathLab/InfoMenu.lean#L77)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i},
  MathLab.FiniteInfo.Compatible f op v →
    ∀ (x : A) {n : ℕ},
      0 < n →
        ∀ {s : Finset (Fin n → A)},
          s.Nonempty →
            ∀ {b : I → ℝ},
              (∀ (i : I), 0 ≤ b i) →
                (∀ (i : I),
                    Real.log ↑(Finset.image (MathLab.FiniteInfo.many f n i) s).card ≤
                      ↑n * b i) →
                  ∃ p,
                    Real.log ↑s.card ≤ ↑n * p.avg MathLab.FiniteInfo.Menu.rate ∧
                      MathLab.FiniteInfo.Menu.feasible b p
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Menu`](../../projects/partial-views/MathLab/InfoMenu.lean#L18), [`MathLab.FiniteInfo.Menu.instFintype`](../../projects/partial-views/MathLab/InfoMenu.lean#L25), [`MathLab.FiniteInfo.Menu.rate`](../../projects/partial-views/MathLab/InfoMenu.lean#L34), [`MathLab.FiniteInfo.Menu.feasible`](../../projects/partial-views/MathLab/InfoMenu.lean#L45), [`MathLab.FiniteInfo.Law.avg`](../../projects/partial-views/MathLab/InfoMinimax.lean#L15), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36), [`MathLab.FiniteInfo.many`](../../projects/partial-views/MathLab/InfoWord.lean#L26).

## 25. [`MathLab.FiniteInfo.Compatible.nest`](../../projects/partial-views/MathLab/InfoSpread.lean#L63)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i},
  MathLab.FiniteInfo.Compatible f op v →
    ∀ (x : A) (z : ℝ) (b : I → ℝ),
      (∃ p, z ≤ p.avg MathLab.FiniteInfo.Menu.rate ∧ MathLab.FiniteInfo.Menu.feasible b p) →
        ∃ p,
          z ≤ p.avg MathLab.FiniteInfo.Menu.rate ∧
            MathLab.FiniteInfo.Menu.feasible b p ∧ MathLab.FiniteInfo.Menu.Nested p
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Menu`](../../projects/partial-views/MathLab/InfoMenu.lean#L18), [`MathLab.FiniteInfo.Menu.instFintype`](../../projects/partial-views/MathLab/InfoMenu.lean#L25), [`MathLab.FiniteInfo.Menu.rate`](../../projects/partial-views/MathLab/InfoMenu.lean#L34), [`MathLab.FiniteInfo.Menu.feasible`](../../projects/partial-views/MathLab/InfoMenu.lean#L45), [`MathLab.FiniteInfo.Law.avg`](../../projects/partial-views/MathLab/InfoMinimax.lean#L15), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36), [`MathLab.FiniteInfo.Menu.Nested`](../../projects/partial-views/MathLab/InfoSpread.lean#L60).

## 26. [`MathLab.FiniteInfo.Compatible.one_letter`](../../projects/partial-views/MathLab/InfoOneLetter.lean#L92)

```lean
∀ {A I : Type} [inst : Fintype A] [inst_1 : Fintype I] {R : I → Type}
  [inst_2 : (i : I) → Fintype (R i)] {f : (i : I) → A → R i} {op : A → A → A}
  {v : (i : I) → R i → R i → R i} {b : I → ℝ},
  MathLab.FiniteInfo.Compatible f op v →
    ∀ (x : A),
      (∀ (i : I), 0 ≤ b i) →
        ∃ p,
          MathLab.FiniteInfo.Menu.feasible b p ∧
            MathLab.FiniteInfo.Menu.Nested p ∧
              (∀ (q : MathLab.FiniteInfo.Law (MathLab.FiniteInfo.Menu f x)),
                  MathLab.FiniteInfo.Menu.feasible b q →
                    q.avg MathLab.FiniteInfo.Menu.rate ≤ p.avg MathLab.FiniteInfo.Menu.rate) ∧
                (∀ (n : ℕ),
                    0 < n →
                      ∀ (s : Finset (Fin n → A)),
                        MathLab.FiniteInfo.Within f b s →
                          Real.log ↑s.card ≤ ↑n * p.avg MathLab.FiniteInfo.Menu.rate) ∧
                  ∀ (n : ℕ),
                    ∃ s,
                      (Antitone fun j => (s j).set) ∧
                        MathLab.FiniteInfo.Within f b (Fintype.piFinset fun j => (s j).set) ∧
                          ↑n * p.avg MathLab.FiniteInfo.Menu.rate ≤
                              Real.log ↑(Fintype.piFinset fun j => (s j).set).card +
                                Real.log ↑(Fintype.card A) ∧
                            (1 < Fintype.card A →
                              ↑n * p.avg MathLab.FiniteInfo.Menu.rate <
                                Real.log ↑(Fintype.piFinset fun j => (s j).set).card +
                                  Real.log ↑(Fintype.card A))
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Within`](../../projects/partial-views/MathLab/InfoCapacity.lean#L17), [`MathLab.FiniteInfo.Menu`](../../projects/partial-views/MathLab/InfoMenu.lean#L18), [`MathLab.FiniteInfo.Menu.instFintype`](../../projects/partial-views/MathLab/InfoMenu.lean#L25), [`MathLab.FiniteInfo.Menu.set`](../../projects/partial-views/MathLab/InfoMenu.lean#L32), [`MathLab.FiniteInfo.Menu.rate`](../../projects/partial-views/MathLab/InfoMenu.lean#L34), [`MathLab.FiniteInfo.Menu.feasible`](../../projects/partial-views/MathLab/InfoMenu.lean#L45), [`MathLab.FiniteInfo.Law.avg`](../../projects/partial-views/MathLab/InfoMinimax.lean#L15), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36), [`MathLab.FiniteInfo.Menu.Nested`](../../projects/partial-views/MathLab/InfoSpread.lean#L60).

## 27. [`MathLab.FiniteInfo.Bits.sharp`](../../projects/partial-views/MathLab/InfoSharp.lean#L59)

```lean
∀ (m n : ℕ),
  0 < n →
    ∀ (w : ℝ),
      0 ≤ w →
        w < 1 →
          ∃ b,
            0 ≤ b ∧
              (∀ (s : Finset (Fin n → Fin m → Bool)),
                  MathLab.FiniteInfo.Within (MathLab.FiniteInfo.Bits.observe m) (fun x => b)
                      s →
                    s.card = 1) ∧
                ∃ p,
                  MathLab.FiniteInfo.Menu.feasible (fun x => b) p ∧
                    w * Real.log ↑(Fintype.card (Fin m → Bool)) ≤
                      ↑n * p.avg MathLab.FiniteInfo.Menu.rate
```

Local references include [`MathLab.FiniteInfo.Law`](../../projects/partial-views/MathLab/InfoBase.lean#L17), [`MathLab.FiniteInfo.Within`](../../projects/partial-views/MathLab/InfoCapacity.lean#L17), [`MathLab.FiniteInfo.Menu`](../../projects/partial-views/MathLab/InfoMenu.lean#L18), [`MathLab.FiniteInfo.Menu.instFintype`](../../projects/partial-views/MathLab/InfoMenu.lean#L25), [`MathLab.FiniteInfo.Menu.rate`](../../projects/partial-views/MathLab/InfoMenu.lean#L34), [`MathLab.FiniteInfo.Menu.feasible`](../../projects/partial-views/MathLab/InfoMenu.lean#L45), [`MathLab.FiniteInfo.Law.avg`](../../projects/partial-views/MathLab/InfoMinimax.lean#L15), [`MathLab.FiniteInfo.Bits.observe`](../../projects/partial-views/MathLab/InfoSharp.lean#L28).

## 28. [`MathLab.FiniteInfo.Corner.gap`](../../projects/partial-views/MathLab/InfoCorner.lean#L68)

```lean
∀ (s : Finset (Fin 3)),
  s.Nonempty →
    MathLab.FiniteInfo.countScore MathLab.FiniteInfo.Corner.see
        MathLab.FiniteInfo.Corner.prices s <
      MathLab.FiniteInfo.score MathLab.FiniteInfo.Corner.see MathLab.FiniteInfo.Corner.prices
        MathLab.FiniteInfo.Corner.p
```

Local references include [`MathLab.FiniteInfo.Corner.see`](../../projects/partial-views/MathLab/InfoCorner.lean#L15), [`MathLab.FiniteInfo.Corner.prices`](../../projects/partial-views/MathLab/InfoCorner.lean#L18), [`MathLab.FiniteInfo.Corner.p`](../../projects/partial-views/MathLab/InfoCorner.lean#L20), [`MathLab.FiniteInfo.score`](../../projects/partial-views/MathLab/InfoScore.lean#L16), [`MathLab.FiniteInfo.countScore`](../../projects/partial-views/MathLab/InfoScore.lean#L20).

## 29. [`MathLab.FiniteInfo.Corner.impossible`](../../projects/partial-views/MathLab/InfoCorner.lean#L76)

```lean
∀ {op : Fin 3 → Fin 3 → Fin 3} {v : Bool → Bool → Bool → Bool},
  ¬MathLab.FiniteInfo.Compatible MathLab.FiniteInfo.Corner.see op v
```

Local references include [`MathLab.FiniteInfo.Corner.see`](../../projects/partial-views/MathLab/InfoCorner.lean#L15), [`MathLab.FiniteInfo.Compatible`](../../projects/partial-views/MathLab/InfoScore.lean#L36).

## 30. [`MathLab.FiniteInfo.Six.single`](../../projects/partial-views/MathLab/InfoSix.lean#L35)

```lean
∀ (s : Finset MathLab.FiniteInfo.Six.Edge),
  s.card ^ 4 ≤
    2 *
      ((Finset.image MathLab.FiniteInfo.Six.row s).card *
          (Finset.image MathLab.FiniteInfo.Six.col s).card) ^
        3
```

Local references include [`MathLab.FiniteInfo.Six.Edge`](../../projects/partial-views/MathLab/InfoSix.lean#L15), [`MathLab.FiniteInfo.Six.row`](../../projects/partial-views/MathLab/InfoSix.lean#L16), [`MathLab.FiniteInfo.Six.col`](../../projects/partial-views/MathLab/InfoSix.lean#L17).

## 31. [`MathLab.FiniteInfo.Six.symmetric`](../../projects/partial-views/MathLab/InfoSix.lean#L40)

```lean
∀ (a b : MathLab.FiniteInfo.Six.Edge),
  ∃ σ,
    (∀ (i j : Fin 3), σ i = σ j → i = j) ∧
      σ (MathLab.FiniteInfo.Six.row a) = MathLab.FiniteInfo.Six.row b ∧
        σ (MathLab.FiniteInfo.Six.col a) = MathLab.FiniteInfo.Six.col b
```

Local references include [`MathLab.FiniteInfo.Six.Edge`](../../projects/partial-views/MathLab/InfoSix.lean#L15), [`MathLab.FiniteInfo.Six.row`](../../projects/partial-views/MathLab/InfoSix.lean#L16), [`MathLab.FiniteInfo.Six.col`](../../projects/partial-views/MathLab/InfoSix.lean#L17).

## 32. [`MathLab.FiniteInfo.Six.six`](../../projects/partial-views/MathLab/InfoSix.lean#L113)

```lean
2 ^ 6 *
    ((Finset.image MathLab.FiniteInfo.Six.rs (MathLab.FiniteInfo.Six.code 6)).card *
        (Finset.image MathLab.FiniteInfo.Six.cs (MathLab.FiniteInfo.Six.code 6)).card) ^
      3 <
  (MathLab.FiniteInfo.Six.code 6).card ^ 4
```

Local references include [`MathLab.FiniteInfo.Six.Edge`](../../projects/partial-views/MathLab/InfoSix.lean#L15), [`MathLab.FiniteInfo.Six.code`](../../projects/partial-views/MathLab/InfoSix.lean#L68), [`MathLab.FiniteInfo.Six.rs`](../../projects/partial-views/MathLab/InfoSix.lean#L74), [`MathLab.FiniteInfo.Six.cs`](../../projects/partial-views/MathLab/InfoSix.lean#L75).

## 33. [`MathLab.FiniteInfo.Transfer.aggregate`](../../projects/partial-views/MathLab/InfoTransfer.lean#L23)

```lean
∀ {B I : Type} [inst : Fintype B] [inst_1 : Fintype I] (source : ℝ) (part : B → ℝ)
  (seen recv : I → B → ℝ) (limit : I → ℝ) (loss : B → ℝ),
  source = ∑ j, part j →
    (∀ (j : B), part j ≤ ∑ i, seen i j + loss j) →
      (∀ (i : I) (j : B), seen i j = recv i j) →
        (∀ (i : I), ∑ j, recv i j ≤ limit i) → source ≤ ∑ i, limit i + ∑ j, loss j
```

## 34. [`MathLab.FiniteInfo.Transfer.mean`](../../projects/partial-views/MathLab/InfoTransfer.lean#L50)

```lean
∀ {I : Type} [inst : Fintype I] {R q h w a t t₀ : ℝ} (v : I → ℝ),
  ↑(Fintype.card I) = q →
    0 < q →
      0 ≤ a →
        0 < t₀ →
          t₀ ≤ t →
            t₀ ≤ 1 →
              (∀ (i : I), t₀ ≤ v i) →
                w ≤ a * q →
                  MathLab.FiniteInfo.Transfer.initial R q h w t ≤
                      ∑ i, MathLab.FiniteInfo.Transfer.wire R (-a) 0 a (v i) →
                    h / q ≤ (3 - t₀) / (2 * t₀) * a
```

Local references include [`MathLab.FiniteInfo.Transfer.initial`](../../projects/partial-views/MathLab/InfoTransfer.lean#L37), [`MathLab.FiniteInfo.Transfer.wire`](../../projects/partial-views/MathLab/InfoTransfer.lean#L40).

## 35. [`MathLab.FiniteInfo.Transfer.calibrate`](../../projects/partial-views/MathLab/InfoTransfer.lean#L44)

```lean
∀ {R u v : ℝ},
  MathLab.FiniteInfo.Transfer.wire R 0 1 0 u = MathLab.FiniteInfo.Transfer.wire R 0 1 0 v →
    u = v
```

Local references include [`MathLab.FiniteInfo.Transfer.wire`](../../projects/partial-views/MathLab/InfoTransfer.lean#L40).

## 36. [`MathLab.FiniteInfo.Transfer.calibrated`](../../projects/partial-views/MathLab/InfoTransfer.lean#L75)

```lean
∀ {I : Type} [inst : Fintype I] {R q h w t L : ℝ} (v s p m : I → ℝ),
  ↑(Fintype.card I) = q →
    0 < t →
      (∀ (i : I),
          MathLab.FiniteInfo.Transfer.wire R 0 1 0 (v i) =
            MathLab.FiniteInfo.Transfer.wire R 0 1 0 t) →
        MathLab.FiniteInfo.Transfer.initial R q h w t ≤
            ∑ i, MathLab.FiniteInfo.Transfer.wire R (m i) (s i) (p i) (v i) + L →
          h - w / 2 ≤ ∑ i, (s i - m i / 2) + (t⁻¹ - 1) * ∑ i, (p i - m i / 2) + L / (2 * t)
```

Local references include [`MathLab.FiniteInfo.Transfer.initial`](../../projects/partial-views/MathLab/InfoTransfer.lean#L37), [`MathLab.FiniteInfo.Transfer.wire`](../../projects/partial-views/MathLab/InfoTransfer.lean#L40).

## 37. [`MathLab.FiniteInfo.Transfer.pure`](../../projects/partial-views/MathLab/InfoTransfer.lean#L95)

```lean
∀ {I : Type} [inst : Fintype I] {R q h w t t₀ P L : ℝ} (v s : I → ℝ),
  ↑(Fintype.card I) = q →
    0 < q →
      0 < t₀ →
        t₀ ≤ t →
          w / 2 ≤ P →
            0 ≤ L →
              (∀ (i : I),
                  MathLab.FiniteInfo.Transfer.wire R 0 1 0 (v i) =
                    MathLab.FiniteInfo.Transfer.wire R 0 1 0 t) →
                MathLab.FiniteInfo.Transfer.initial R q h (w * q) t ≤
                    ∑ i, MathLab.FiniteInfo.Transfer.wire R w (s i) P (v i) + L →
                  h / q ≤ (∑ i, s i) / q + (t₀⁻¹ - 1) * (P - w / 2) + L / (2 * t₀ * q)
```

Local references include [`MathLab.FiniteInfo.Transfer.initial`](../../projects/partial-views/MathLab/InfoTransfer.lean#L37), [`MathLab.FiniteInfo.Transfer.wire`](../../projects/partial-views/MathLab/InfoTransfer.lean#L40).

## 38. [`MathLab.FiniteInfo.Transfer.stretch`](../../projects/partial-views/MathLab/InfoTransfer.lean#L114)

```lean
∀ {h s C : ℝ}, (∀ (n : ℕ), 0 < n → ↑n * h ≤ ↑n * s + C) → h ≤ s
```

## 39. [`MathLab.FiniteInfo.Pairs.bound`](../../projects/partial-views/MathLab/InfoSlices.lean#L89)

```lean
∀ {A B C : Type} [Fintype A] (s : Finset (A × B × C)),
  (MathLab.FiniteInfo.Pairs.view Prod.fst s).card ≤ 32 →
    (MathLab.FiniteInfo.Pairs.view Prod.snd s).card ≤ 32 →
      (Finset.image Prod.snd s).card ≤ 32 → s.card ≤ 164
```

Local references include [`MathLab.FiniteInfo.Pairs.view`](../../projects/partial-views/MathLab/InfoSlices.lean#L62).

## 40. [`MathLab.FiniteInfo.Pairs.attain`](../../projects/partial-views/MathLab/InfoThirtyTwo.lean#L41)

```lean
∀ {A B C : Type} [inst : Fintype A] [inst_1 : Fintype B] [inst_2 : Fintype C],
  6 ≤ Fintype.card A →
    6 ≤ Fintype.card B →
      6 ≤ Fintype.card C →
        ∃ s,
          s.card = 164 ∧
            (MathLab.FiniteInfo.Pairs.view Prod.fst s).card ≤ 32 ∧
              (MathLab.FiniteInfo.Pairs.view Prod.snd s).card ≤ 32 ∧
                (Finset.image Prod.snd s).card ≤ 32
```

Local references include [`MathLab.FiniteInfo.Pairs.view`](../../projects/partial-views/MathLab/InfoSlices.lean#L62).

## 41. [`MathLab.FiniteInfo.Pairs.five`](../../projects/partial-views/MathLab/InfoThirtyTwo.lean#L87)

```lean
have T := Fin 5 → Bool;
IsGreatest {m | ∃ s, s.card = m ∧ MathLab.FiniteInfo.Pairs.fits s} 164
```

Local references include [`MathLab.FiniteInfo.Pairs.fits`](../../projects/partial-views/MathLab/InfoThirtyTwo.lean#L81).

## 42. [`MathLab.FiniteInfo.Pairs.plan_upper`](../../projects/partial-views/MathLab/InfoTracks.lean#L61)

```lean
∀ {m n p u v w : ℕ} (s : Finset (Fin m × Fin n × Fin p)),
  MathLab.FiniteInfo.Pairs.tracks s u v w →
    ∃ b c,
      MathLab.FiniteInfo.Pairs.Plan n p u v b c ∧
        s.card ≤ MathLab.FiniteInfo.Pairs.value w b c
```

Local references include [`MathLab.FiniteInfo.Pairs.Plan`](../../projects/partial-views/MathLab/InfoTracks.lean#L17), [`MathLab.FiniteInfo.Pairs.value`](../../projects/partial-views/MathLab/InfoTracks.lean#L21), [`MathLab.FiniteInfo.Pairs.tracks`](../../projects/partial-views/MathLab/InfoTracks.lean#L45).

## 43. [`MathLab.FiniteInfo.Pairs.plan_lower`](../../projects/partial-views/MathLab/InfoRectangles.lean#L63)

```lean
∀ {m n p u v : ℕ} {b c : Fin m → ℕ},
  MathLab.FiniteInfo.Pairs.Plan n p u v b c →
    ∀ (w : ℕ),
      ∃ s,
        MathLab.FiniteInfo.Pairs.tracks s u v w ∧
          s.card = MathLab.FiniteInfo.Pairs.value w b c
```

Local references include [`MathLab.FiniteInfo.Pairs.Plan`](../../projects/partial-views/MathLab/InfoTracks.lean#L17), [`MathLab.FiniteInfo.Pairs.value`](../../projects/partial-views/MathLab/InfoTracks.lean#L21), [`MathLab.FiniteInfo.Pairs.tracks`](../../projects/partial-views/MathLab/InfoTracks.lean#L45).

## 44. [`MathLab.FiniteInfo.Pairs.exact_plan`](../../projects/partial-views/MathLab/InfoRectangles.lean#L108)

```lean
∀ {m n p u v w k : ℕ},
  (∃ s, MathLab.FiniteInfo.Pairs.tracks s u v w ∧ k ≤ s.card) ↔
    ∃ b c,
      MathLab.FiniteInfo.Pairs.Plan n p u v b c ∧ k ≤ MathLab.FiniteInfo.Pairs.value w b c
```

Local references include [`MathLab.FiniteInfo.Pairs.Plan`](../../projects/partial-views/MathLab/InfoTracks.lean#L17), [`MathLab.FiniteInfo.Pairs.value`](../../projects/partial-views/MathLab/InfoTracks.lean#L21), [`MathLab.FiniteInfo.Pairs.tracks`](../../projects/partial-views/MathLab/InfoTracks.lean#L45).

## 45. [`MathLab.FiniteInfo.Pairs.cut_exists`](../../projects/partial-views/MathLab/InfoPivot.lean#L84)

```lean
∀ {m n p u v w : ℕ} {b c : Fin m → ℕ},
  0 < w →
    w ≤ n * p →
      MathLab.FiniteInfo.Pairs.Plan n p u v b c →
        (∃ a ≤ n,
            MathLab.FiniteInfo.Pairs.Side p w a ∧
              MathLab.FiniteInfo.Pairs.Cut b c a (MathLab.FiniteInfo.Pairs.depth a w)) ∨
          ∃ a ≤ p,
            MathLab.FiniteInfo.Pairs.Side n w a ∧
              MathLab.FiniteInfo.Pairs.Cut c b a (MathLab.FiniteInfo.Pairs.depth a w)
```

Local references include [`MathLab.FiniteInfo.Pairs.Side`](../../projects/partial-views/MathLab/InfoPivot.lean#L15), [`MathLab.FiniteInfo.Pairs.depth`](../../projects/partial-views/MathLab/InfoPivot.lean#L17), [`MathLab.FiniteInfo.Pairs.Cut`](../../projects/partial-views/MathLab/InfoPivot.lean#L30), [`MathLab.FiniteInfo.Pairs.Plan`](../../projects/partial-views/MathLab/InfoTracks.lean#L17).

## 46. [`MathLab.FiniteInfo.Pairs.candidate_upper`](../../projects/partial-views/MathLab/InfoAllocate.lean#L103)

```lean
∀ {m n p u v w a : ℕ} {b c : Fin m → ℕ},
  0 < w →
    MathLab.FiniteInfo.Pairs.Plan n p u v b c →
      MathLab.FiniteInfo.Pairs.Side p w a →
        MathLab.FiniteInfo.Pairs.Cut b c a (MathLab.FiniteInfo.Pairs.depth a w) →
          MathLab.FiniteInfo.Pairs.value w b c ≤ MathLab.FiniteInfo.Pairs.candidate m u v w a
```

Local references include [`MathLab.FiniteInfo.Pairs.candidate`](../../projects/partial-views/MathLab/InfoPayments.lean#L93), [`MathLab.FiniteInfo.Pairs.Side`](../../projects/partial-views/MathLab/InfoPivot.lean#L15), [`MathLab.FiniteInfo.Pairs.depth`](../../projects/partial-views/MathLab/InfoPivot.lean#L17), [`MathLab.FiniteInfo.Pairs.Cut`](../../projects/partial-views/MathLab/InfoPivot.lean#L30), [`MathLab.FiniteInfo.Pairs.Plan`](../../projects/partial-views/MathLab/InfoTracks.lean#L17), [`MathLab.FiniteInfo.Pairs.value`](../../projects/partial-views/MathLab/InfoTracks.lean#L21).

## 47. [`MathLab.FiniteInfo.Pairs.candidate_lower`](../../projects/partial-views/MathLab/InfoFill.lean#L123)

```lean
∀ {n p w a : ℕ},
  0 < w →
    a ≤ n →
      MathLab.FiniteInfo.Pairs.Side p w a →
        ∀ (m u v : ℕ),
          ∃ b c,
            MathLab.FiniteInfo.Pairs.Plan n p u v b c ∧
              MathLab.FiniteInfo.Pairs.value w b c =
                MathLab.FiniteInfo.Pairs.candidate m u v w a
```

Local references include [`MathLab.FiniteInfo.Pairs.candidate`](../../projects/partial-views/MathLab/InfoPayments.lean#L93), [`MathLab.FiniteInfo.Pairs.Side`](../../projects/partial-views/MathLab/InfoPivot.lean#L15), [`MathLab.FiniteInfo.Pairs.Plan`](../../projects/partial-views/MathLab/InfoTracks.lean#L17), [`MathLab.FiniteInfo.Pairs.value`](../../projects/partial-views/MathLab/InfoTracks.lean#L21).

## 48. [`MathLab.FiniteInfo.Pairs.fast`](../../projects/partial-views/MathLab/InfoFast.lean#L24)

```lean
∀ {m n p u v w k : ℕ},
  0 < w →
    w ≤ n * p →
      ((∃ s, MathLab.FiniteInfo.Pairs.tracks s u v w ∧ k ≤ s.card) ↔
        (∃ a ≤ n,
            MathLab.FiniteInfo.Pairs.Side p w a ∧
              k ≤ MathLab.FiniteInfo.Pairs.candidate m u v w a) ∨
          ∃ a ≤ p,
            MathLab.FiniteInfo.Pairs.Side n w a ∧
              k ≤ MathLab.FiniteInfo.Pairs.candidate m v u w a)
```

Local references include [`MathLab.FiniteInfo.Pairs.candidate`](../../projects/partial-views/MathLab/InfoPayments.lean#L93), [`MathLab.FiniteInfo.Pairs.Side`](../../projects/partial-views/MathLab/InfoPivot.lean#L15), [`MathLab.FiniteInfo.Pairs.tracks`](../../projects/partial-views/MathLab/InfoTracks.lean#L45).

## 49. [`MathLab.FiniteInfo.Pairs.greatest`](../../projects/partial-views/MathLab/InfoFast.lean#L91)

```lean
∀ (m n p u v w : ℕ),
  IsGreatest {k | ∃ s, MathLab.FiniteInfo.Pairs.tracks s u v w ∧ s.card = k}
    (MathLab.FiniteInfo.Pairs.run m n p u v w)
```

Local references include [`MathLab.FiniteInfo.Pairs.run`](../../projects/partial-views/MathLab/InfoFast.lean#L47), [`MathLab.FiniteInfo.Pairs.tracks`](../../projects/partial-views/MathLab/InfoTracks.lean#L45).

## 50. [`MathLab.FiniteInfo.Pairs.same`](../../projects/partial-views/MathLab/InfoPairTests.lean#L17)

```lean
IsGreatest {k | ∃ s, MathLab.FiniteInfo.Pairs.tracks s 32 32 32 ∧ s.card = k} 164
```

Local references include [`MathLab.FiniteInfo.Pairs.tracks`](../../projects/partial-views/MathLab/InfoTracks.lean#L45).

## 51. [`MathLab.FiniteInfo.Pairs.unequal`](../../projects/partial-views/MathLab/InfoPairTests.lean#L27)

```lean
IsGreatest {k | ∃ s, MathLab.FiniteInfo.Pairs.tracks s 19 70 7 ∧ s.card = k} 80
```

Local references include [`MathLab.FiniteInfo.Pairs.tracks`](../../projects/partial-views/MathLab/InfoTracks.lean#L45).
