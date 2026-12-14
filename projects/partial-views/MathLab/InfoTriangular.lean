module

public import MathLab.InfoPrices

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

namespace Law

theorem map_congr_mass (p : Law A) {f g : A → B}
    (h : ∀ a, 0 < p a → f a = g a) : p.map f = p.map g := by
  ext b
  rw [map_apply, map_apply]
  refine sum_congr rfl fun a _ => ?_
  rcases (p.nonneg a).eq_or_lt with ha | ha
  · simp [← ha]
  · rw [h a ha]

theorem given_letter (p : Law A) (f : A → B) {b : B} (hb : 0 < p.map f b)
    {x : A} (hx : 0 < p.given f b x) : f x = b := by
  have h := mul_pos hb hx
  rw [given_mass] at h
  by_contra he
  simp [he] at h

end Law

variable {T : I → Type} [∀ i, Fintype (T i)] (f : ∀ i, A → R i) (g : ∀ i, A → B → T i)
    (c : I → ℝ)

/-- The second report may use the first input as well as the second. -/
def triangular (i : I) (z : A × B) : R i × T i := (f i z.1, g i z.1 z.2)

def parallel (r : ∀ i, B → T i) (i : I) : A × B → R i × T i := Prod.map (f i) (r i)

theorem after_tri (p : Law (A × B)) :
    after c p Prod.fst Prod.snd (fun i z => g i z.1 z.2) =
      ∑ a, p.map Prod.fst a * score (fun i => g i a) c ((p.given Prod.fst a).map Prod.snd) := by
  rw [after_eq]
  refine sum_congr rfl fun a _ => ?_
  rcases ((p.map Prod.fst).nonneg a).eq_or_lt with h | h
  · simp [← h]
  have he (i : I) : (p.given Prod.fst a).map (fun z => g i z.1 z.2) =
      ((p.given Prod.fst a).map Prod.snd).map (g i a) := by
    rw [Law.map_map]
    apply Law.map_congr_mass
    intro z hz
    simp only [comp_apply, p.given_letter Prod.fst h hz]
  simp only [he, score]

theorem triangular_chain (hc : ∀ i, 0 ≤ c i) (p : Law (A × B)) :
    score (triangular f g) c p ≤ score f c (p.map Prod.fst) +
      ∑ a, p.map Prod.fst a * score (fun i => g i a) c ((p.given Prod.fst a).map Prod.snd) := by
  have h := split_score c hc p Prod.fst Prod.snd f (fun i z => g i z.1 z.2)
  change (p.map id).H - _ ≤ _ at h
  rw [Law.map_id, after_tri] at h
  exact h

theorem triangular_bound (hc : ∀ i, 0 ≤ c i) {s t : ℝ}
    (hf : ∀ p, score f c p ≤ s) (hg : ∀ a p, score (fun i => g i a) c p ≤ t)
    (q : Law (A × B)) : score (triangular f g) c q ≤ s + t :=
  (triangular_chain _ _ _ hc q).trans (add_le_add (hf _)
    (average_bound (q.map Prod.fst) _ _ (fun a => hg a _)))

theorem parallel_bound (r : ∀ i, B → T i) (hc : ∀ i, 0 ≤ c i) {s t : ℝ}
    (hf : ∀ p, score f c p ≤ s) (hr : ∀ q, score r c q ≤ t) (p : Law (A × B)) :
    score (parallel f r) c p ≤ s + t :=
  triangular_bound f (fun i _ => r i) c hc hf (fun _ => hr) p

theorem parallel_exact (r : ∀ i, B → T i) (p : Law A) (q : Law B) :
    score (parallel f r) c (p.prod q) = score f c p + score r c q := by
  simp only [score, parallel, Law.map_prod, Law.H_prod, mul_add, sum_add_distrib]
  rw [sub_add_sub_comm]

theorem parallel_best {c : I → ℝ} (r : ∀ i, B → T i) (hc : ∀ i, 0 ≤ c i)
    {p : Law A} {q : Law B} (hp : Best f c p) (hq : Best r c q) :
    Best (parallel f r) c (p.prod q) := by
  intro v
  rw [parallel_exact]
  exact parallel_bound f c r hc hp hq v

end MathLab.FiniteInfo

