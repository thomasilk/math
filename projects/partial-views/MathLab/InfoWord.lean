module

public import MathLab.InfoTriangular

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

theorem Law.H_only [Subsingleton A] (p : Law A) : p.H = 0 := by
  obtain ⟨a, _⟩ := p.some_pos
  have h (x : A) : p x = 1 := by
    have e : (∑ y, p y) = p x :=
      sum_eq_single x (fun b _ hb => False.elim (hb (Subsingleton.elim _ _)))
        (by simp)
    exact e.symm.trans p.sum_mass
  simp [H_eq, h]

variable (f : ∀ i, A → R i) (c : I → ℝ)

/-- Apply each measurement at all coordinates of a word. -/
def many (n : ℕ) (i : I) (w : Fin n → A) (j : Fin n) := f i (w j)

def cut (A : Type) (n : ℕ) : (Fin (n+1) → A) ≃ A × (Fin n → A) :=
  (Fin.consEquiv fun _ => A).symm

theorem score_cut (n : ℕ) (p : Law (Fin (n+1) → A)) :
    score (many f (n+1)) c p = score (parallel f (many f n)) c (p.map (cut A n)) := by
  rw [score, score, Law.H_inj p (cut A n).injective]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← Law.H_inj (p.map _) (cut (R i) n).injective, Law.map_map, Law.map_map]
  rfl

theorem word_bound (hc : ∀ i, 0 ≤ c i) {z : ℝ}
    (hz : ∀ p, score f c p ≤ z) (n : ℕ) (p : Law (Fin n → A)) :
    score (many f n) c p ≤ n * z := by
  induction n with
  | zero => simp [score, Law.H_only]
  | succ n ih =>
    rw [score_cut, Nat.cast_succ, add_mul, one_mul, add_comm ((n : ℝ) * z)]
    exact parallel_bound f c _ hc hz ih _

theorem word_count (hc : ∀ i, 0 ≤ c i) {z : ℝ}
    (hz : ∀ p, score f c p ≤ z) {n : ℕ} {s : Finset (Fin n → A)} (hs : s.Nonempty) :
    countScore (many f n) c s ≤ n * z :=
  (count_le _ c hc hs).trans (word_bound f c hc hz n _)

omit [Fintype A] [∀ i, Fintype (R i)] in
theorem countScore_many {n : ℕ} (s : Finset (Fin n → A)) :
    countScore (many f n) c s = Real.log s.card -
      ∑ i, c i * Real.log (s.image (many f n i)).card := by
  rw [countScore]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (fun dec : DecidableEq (Fin n → R i) =>
    c i * Real.log (@Finset.image _ _ dec (many f n i) s).card) (Subsingleton.elim _ _)

/-- Every deterministic code with fixed individual output budgets obeys the
single-letter dual bound. The input set may correlate all its coordinates. -/
theorem word_budget (hc : ∀ i, 0 ≤ c i) {z : ℝ}
    (hz : ∀ p, score f c p ≤ z) {n : ℕ} {s : Finset (Fin n → A)} (hs : s.Nonempty)
    (cost : I → ℝ) (hcost : ∀ i, Real.log (s.image (many f n i)).card ≤ n * cost i) :
    Real.log s.card ≤ n * (z + ∑ i, c i * cost i) := by
  rw [mul_add, mul_sum]
  have h := word_count f c hc hz hs
  rw [countScore_many, sub_le_iff_le_add] at h
  refine h.trans (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
  rw [mul_left_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (hcost i) (hc i)

variable {n : ℕ}

omit [Fintype A] in
/-- Product codes have exactly additive logarithmic size. -/
theorem log_product (s : Fin n → Finset A) (hs : ∀ j, (s j).Nonempty) :
    Real.log (Fintype.piFinset s).card = ∑ j, Real.log (s j).card := by
  rw [Fintype.card_piFinset, Nat.cast_prod, Real.log_prod]
  exact fun i _ => (Law.cast_card_pos (hs i)).ne'

omit [Fintype A] [Fintype I] [∀ i, Fintype (R i)] in
theorem log_reports (s : Fin n → Finset A) (hs : ∀ j, (s j).Nonempty) (i : I) :
    Real.log ((Fintype.piFinset s).image (many f n i)).card =
      ∑ j, Real.log ((s j).image (f i)).card := by
  have he : (Fintype.piFinset s).image (many f n i) =
      Fintype.piFinset (fun j => (s j).image (f i)) :=
    (Fintype.piFinset_image (fun _ => f i) s).symm
  rw [he, log_product _ (fun j => (hs j).image _)]

omit [Fintype A] [∀ i, Fintype (R i)] in
theorem product_score (s : Fin n → Finset A) (hs : ∀ j, (s j).Nonempty) :
    countScore (many f n) c (Fintype.piFinset s) = ∑ j, countScore f c (s j) := by
  rw [countScore_many]
  simp only [countScore, log_product s hs, log_reports f s hs, sum_sub_distrib, mul_sum]
  rw [sum_comm (f := fun i j => c i * Real.log ((s j).image (f i)).card)]

end MathLab.FiniteInfo

