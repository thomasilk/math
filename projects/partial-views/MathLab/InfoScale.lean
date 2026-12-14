module

public import MathLab.InfoStrict

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}

/-- Counting strict drops using only natural-number arithmetic. -/
theorem Compatible.drops (k : Compatible f op v) (x : A)
    (c : ℕ → I → ℝ) (hc : ∀ n i, 0 ≤ c n i) (hcd : ∀ n i, c n i ≤ c (n+1) i)
    (n : ℕ) (h : ∀ j < n, block f (c (j+1)) x ≠ block f (c j) x) :
    2^n * (block f (c n) x).card ≤ (block f (c 0) x).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := k.half (hc n) (hcd n) x (ssubset_of_subset_of_ne (k.refine (hc n) (hcd n) x)
      (h n (Nat.lt_succ_self _)))
    rw [pow_succ, mul_assoc]
    exact le_trans (Nat.mul_le_mul_left _ he) (ih fun j hj => h j (Nat.lt_succ_of_lt hj))

/-- Each tied price with different possible optimal supports consumes at least
one bit of the original alphabet size. -/
theorem Compatible.ties (k : Compatible f op v) (x : A)
    (c : ℕ → I → ℝ) (hc : ∀ n i, 0 ≤ c n i) (hcd : ∀ n i, c n i ≤ c (n+1) i)
    (hlt : ∀ n i, 0 < c (n+1) i → c n i < c (n+1) i)
    (n : ℕ) (h : ∀ j < n, inner f (c j) x ≠ block f (c j) x) : 2^n ≤ Fintype.card A := by
  have hdrop (j : ℕ) (hj : j < n) : block f (c (j+1)) x ≠ block f (c j) x := by
    intro he
    have hs := k.crossing (hc j) (hcd j) (hlt j) x
    rw [he] at hs
    exact h j hj (Subset.antisymm (k.inner_subset _ _) hs)
  have hpos := card_pos.mpr (k.block_square (hc n) x).ne
  calc 2^n = 2^n * 1 := (mul_one _).symm
       _ ≤ 2^n * (block f (c n) x).card := Nat.mul_le_mul_left _ hpos
       _ ≤ (block f (c 0) x).card := k.drops x c hc hcd n hdrop
       _ ≤ Fintype.card A := card_le_univ _

theorem Compatible.ties_ray (k : Compatible f op v) (x : A)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) (ht' : StrictMono t)
    (n : ℕ) (h : ∀ j < n, inner f (fun i => t j * w i) x ≠
      block f (fun i => t j * w i) x) : 2^n ≤ Fintype.card A := by
  refine k.ties x (fun j i => t j * w i) (fun j i => mul_nonneg (ht j) (hw i))
    (fun j i => mul_le_mul_of_nonneg_right (ht' (Nat.lt_succ_self _)).le (hw i)) ?_ n h
  intro j i hpos
  exact mul_lt_mul_of_pos_right (ht' (Nat.lt_succ_self j))
    (pos_of_mul_pos_right hpos (ht _))

/-- At an exceptional price the smallest block is also an optimizer. -/
theorem Compatible.inner_best (k : Compatible f op v) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (x : A) :
    Square op (inner f c x) ∧
    countScore f c (inner f c x) = countScore f c (block f c x) := by
  obtain ⟨q, hq, hx⟩ := k.thin_at c x
  have hb := hq.balance k hc
  have hs := hb.square k.letters
  rw [hq.inner_eq k hc hx]
  refine ⟨hs, le_antisymm ((count_le f c hc hs.ne).trans (k.block_best hc _ _)) ?_⟩
  exact ((count_le f c hc (k.block_square hc x).ne).trans (hq.best _)).trans_eq
    ((congrArg (score f c) (hb.flat k.letters).eq_uniform).trans (k.count_eq c hs))

end MathLab.FiniteInfo

