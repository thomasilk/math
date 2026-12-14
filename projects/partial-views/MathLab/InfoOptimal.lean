module

public import MathLab.InfoScore

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}
    {c : I → ℝ}

theorem seen_pair (p : Law A) (g : A → B) {r : B → B → B} (l : Latin r)
    (e : ∀ a b, g (op a b) = r (g a) (g b)) :
    ((p.prod p).map (fun z => (g (table op z), (g ∘ Prod.fst) z))).H =
      (p.map g).H + (p.map g).H := by
  rw [← Law.H_prod, ← Law.H_inj ((p.map g).prod (p.map g)) l.keep_left,
    ← Law.map_prod, Law.map_map]
  apply congrArg Law.H
  exact congrArg (p.prod p).map (funext fun z => Prod.ext (e z.1 z.2) rfl)

/-- Doubling with two independent inputs. -/
theorem Compatible.double (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i) (p : Law A) :
    score f c p + score f c p ≤ score f c (p.mix op) +
      ∑ b, (p.mix op) b * score f c (((p.prod p).given (table op) b).map Prod.fst) := by
  have h := split_score c hc (p.prod p) (table op) Prod.fst f
    (fun i => f i ∘ Prod.fst)
  rw [after_simple, Law.H_inj _ k.letters.keep_left, Law.H_prod] at h
  have hrow (i : I) := seen_pair p (f i) (k.symbols i) (k.hom i)
  simp only [hrow, mul_add, sum_add_distrib] at h
  rw [score, sub_add_sub_comm]
  exact h

theorem Compatible.mix_optimal (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i) (p : Law A)
    (hp : ∀ q, score f c q ≤ score f c p) : score f c p ≤ score f c (p.mix op) := by
  have h := k.double hc p
  have ht := average_bound (p.mix op)
    (fun b => score f c (((p.prod p).given (table op) b).map Prod.fst)) (score f c p)
    (fun _ => hp _)
  exact le_of_add_le_add_right (h.trans (add_le_add le_rfl ht))

/-- A finite extremum theorem for arbitrary Latin operations.
The best entropy score over all laws and the best log-cardinality score
over all nonempty subsets are both attained by a square subtable. -/
theorem Compatible.optimal [Nonempty A] (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i) :
    ∃ s : Finset A, ∃ hs : Square op s,
      score f c (Law.uniform s hs.ne) = countScore f c s ∧
      (∀ q, score f c q ≤ countScore f c s) ∧
      (∀ t : Finset A, t.Nonempty → countScore f c t ≤ countScore f c s) := by
  obtain ⟨p, hp, hmax⟩ := Law.tie_break (continuous_score f c)
  have hb := p.balanced_of_mix k.letters (hmax _ (k.mix_optimal hc p hp))
  have hs := hb.square k.letters
  have he : score f c p = countScore f c p.supp :=
    (congrArg (score f c) (hb.flat k.letters).eq_uniform).trans (k.count_eq c hs)
  exact ⟨_, hs, k.count_eq c hs, fun q => (hp q).trans_eq he,
    fun t ht => (count_le f c hc ht).trans ((hp _).trans_eq he)⟩

/-- It suffices to check square subtables. -/
theorem Compatible.test [Nonempty A] (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (d : ℝ) :
    (∀ p, score f c p ≤ d) ↔ (∀ s, Square op s → countScore f c s ≤ d) := by
  constructor
  · intro h s hs
    exact (count_le f c hc hs.ne).trans (h _)
  · intro h p
    obtain ⟨s, hs, _, hp, _⟩ := k.optimal hc
    exact (hp p).trans (h s hs)

theorem Compatible.test_sets [Nonempty A] (k : Compatible f op v) (hc : ∀ i, 0 ≤ c i)
    (d : ℝ) :
    (∀ s : Finset A, s.Nonempty → countScore f c s ≤ d) ↔
      (∀ s, Square op s → countScore f c s ≤ d) := by
  constructor
  · exact fun h s hs => h s hs.ne
  · exact fun h _ ht => (count_le f c hc ht).trans ((k.test hc d).mpr h _)

end MathLab.FiniteInfo

