module

public import MathLab.InfoSpread
public import MathLab.InfoLayers

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}
    {x : A} {b : I → ℝ} {p : Law (Menu f x)}

namespace Menu

def rank (a : Menu f x) := a.set.card

theorem Nested.incl (h : Nested p) (u : Menu f x) (hu : u ∈ p.supp)
    (w : Menu f x) (hw : w ∈ p.supp) (he : u.rank ≤ w.rank) : u.set ⊆ w.set := by
  rcases h u hu w hw with h'|h'
  · exact h'
  · exact (eq_of_subset_of_card_le h' he).symm.subset

end Menu

theorem Compatible.rate_inc (k : Compatible f op v) :
    p.Increasing Menu.rank Menu.rate := by
  intro u _ w _ he
  exact Real.log_le_log (Law.cast_card_pos (show u.set.Nonempty from ⟨x,k.menu_ne _⟩))
    (by exact_mod_cast (he : u.set.card ≤ w.set.card))

theorem Compatible.cost_inc (k : Compatible f op v) (hp : Menu.Nested p) (i : I) :
    p.Increasing Menu.rank (Menu.cost i) := by
  intro u hu w hw he
  have h1 : (u.set.image (f i)).Nonempty :=
    (show u.set.Nonempty from ⟨x,k.menu_ne _⟩).image _
  have h2 := card_le_card (image_mono (f i) (hp.incl u hu w hw he))
  exact Real.log_le_log (Law.cast_card_pos h1) (by exact_mod_cast h2)

theorem Compatible.rate_le (k : Compatible f op v) (a : Menu f x) :
    a.rate ≤ Real.log (Fintype.card A) :=
  Real.log_le_log (Law.cast_card_pos (show a.set.Nonempty from ⟨x,k.menu_ne _⟩))
    (by exact_mod_cast card_le_univ a.set)

theorem Compatible.cost_le (k : Compatible f op v) (i : I) (a : Menu f x) :
    Menu.cost i a ≤ Real.log (Fintype.card A) :=
  Real.log_le_log (Law.cast_card_pos ((show a.set.Nonempty from ⟨x,k.menu_ne _⟩).image (f i)))
    (by exact_mod_cast (card_image_le.trans (card_le_univ a.set)))

/-- Joint rounding. The same nested product of letters respects all budgets,
losing at most one alphabet symbol from the continuous optimum. -/
theorem Compatible.round_nested (k : Compatible f op v) (h : Menu.Nested p)
    (hp : Menu.feasible b p) (n : ℕ) :
    ∃ s : Fin n → Menu f x,
      Antitone (fun j => (s j).set) ∧
      Within f b (Fintype.piFinset fun j => (s j).set) ∧
      (n * p.avg Menu.rate ≤
        Real.log (Fintype.piFinset fun j => (s j).set).card + Real.log (Fintype.card A)) ∧
      (1 < Fintype.card A → n * p.avg Menu.rate <
        Real.log (Fintype.piFinset fun j => (s j).set).card + Real.log (Fintype.card A)) := by
  obtain ⟨s,hs⟩ := p.quantile Menu.rank n
  let t := fun j => (s j).set
  have ht (j : Fin n) : (t j).Nonempty := ⟨x,k.menu_ne _⟩
  have hd : Antitone t := fun i j hij =>
    h.incl _ (hs.mem j) _ (hs.mem i) (hs.desc hij)
  have hw : Within f b (Fintype.piFinset t) := by
    refine ⟨⟨fun _ => x, Fintype.mem_piFinset.mpr (fun j => k.menu_ne _)⟩, fun i => ?_⟩
    rw [log_reports f t ht i]
    exact (hs.bounds (Menu.cost i) _ (fun a _ => k.cost_nonneg i a)
      (fun a _ => k.cost_le i a) (k.cost_inc h i)).1.trans
        (mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg n))
  have he := (hs.bounds Menu.rate _ (fun a _ => k.rate_nonneg a)
    (fun a _ => k.rate_le a) k.rate_inc).2
  refine ⟨s,hd,hw,?_,fun hA => ?_⟩
  · rw [log_product t ht]
    exact he.1
  · rw [log_product t ht]
    exact he.2 (Real.log_pos (by exact_mod_cast hA))

theorem Compatible.best_nested (k : Compatible f op v) (x : A) (hb : ∀ i, 0 ≤ b i) :
    ∃ p : Law (Menu f x), Menu.feasible b p ∧ Menu.Nested p ∧
      ∀ q : Law (Menu f x), Menu.feasible b q → q.avg Menu.rate ≤ p.avg Menu.rate := by
  obtain ⟨p,hp,hm⟩ := Menu.maximizing f x hb
  obtain ⟨q,hq,he,hn⟩ := k.nest x (p.avg Menu.rate) b ⟨p,le_rfl,hp⟩
  exact ⟨q, he, hn, fun r hr => (hm r hr).trans hq⟩

/-- Finite-length capacity theorem, independent of the number of observers. -/
theorem Compatible.one_letter (k : Compatible f op v) (x : A) (hb : ∀ i, 0 ≤ b i) :
    ∃ p : Law (Menu f x), Menu.feasible b p ∧ Menu.Nested p ∧
      (∀ q : Law (Menu f x), Menu.feasible b q → q.avg Menu.rate ≤ p.avg Menu.rate) ∧
      (∀ n : ℕ, 0 < n → ∀ s : Finset (Fin n → A), Within f b s →
        Real.log s.card ≤ n * p.avg Menu.rate) ∧
      (∀ n : ℕ, ∃ s : Fin n → Menu f x,
        Antitone (fun j => (s j).set) ∧
        Within f b (Fintype.piFinset fun j => (s j).set) ∧
        (n * p.avg Menu.rate ≤
          Real.log (Fintype.piFinset fun j => (s j).set).card + Real.log (Fintype.card A)) ∧
        (1 < Fintype.card A → n * p.avg Menu.rate <
          Real.log (Fintype.piFinset fun j => (s j).set).card + Real.log (Fintype.card A))) := by
  obtain ⟨p,hp,hn,hm⟩ := k.best_nested x hb
  refine ⟨p,hp,hn,hm,?_,k.round_nested hn hp⟩
  intro n hn' s hs
  obtain ⟨q,hq,he⟩ := k.dominate x hn' hs.1 hb hs.2
  exact hq.trans (mul_le_mul_of_nonneg_left (hm q he) (Nat.cast_nonneg n))

end MathLab.FiniteInfo

