module

public import MathLab.CodePrefix

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {b c : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ}

/-- The tail readings of an arbitrary digit stream remain bounded. -/
structure Fits (b : ℕ → ℕ) (x : ℕ → ℝ) : Prop where
  bound : ∃ C : ℝ, ∀ n, x n ≤ C
  read : ∀ n, x n = letter (b n) (x (n+1))

def Names (b : ℕ → ℕ) (t : ℝ) : Prop := ∃ x, Fits b x ∧ x 0 = t

theorem Fits.pos (hx : Fits b x) (n : ℕ) : 0 < x n := by
  rw [hx.read n]
  exact letter_pos _ _

theorem Fits.exp (hx : Fits b x) (n : ℕ) :
    Real.exp (x n) = x (n+1) + (b n + 2 : ℝ) := by
  have hp := hx.pos (n+1)
  rw [hx.read n,letter,max_eq_left hp.le,Real.exp_log (by positivity)]

theorem Fits.error (hx : Fits b x) (hy : Fits c y) (n k : ℕ)
    (he : ∀ j < k, b (n+j) = c (n+j)) :
    dist (x n) (y n) ≤ (1/2)^k * dist (x (n+k)) (y (n+k)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hp := he 0 (Nat.zero_lt_succ k)
    rw [Nat.add_zero] at hp
    have hh := letter_dist (c n) (x (n+1)) (y (n+1))
    have ht := ih (n+1) (fun j hj => by
      rw [show n+1+j = n+(j+1) by omega]
      exact he _ (by omega))
    rw [show n+1+k = n+k.succ by omega] at ht
    rw [hx.read n,hy.read n,hp,pow_succ',mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left ht (by norm_num))

theorem Fits.unique (hx : Fits b x) (hy : Fits b y) : x = y := by
  obtain ⟨A,hA⟩ := hx.bound
  obtain ⟨B,hB⟩ := hy.bound
  have ha := hx.pos 0
  have hb := hy.pos 0
  have hp : 0 < A+B := by linarith [hA 0,hB 0]
  have hu (k : ℕ) : dist (x k) (y k) ≤ A+B := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hA 0,hB 0,hA k,hB k,hx.pos k,hy.pos k]
  funext n
  by_contra hn
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos (dist_pos.mpr hn) hp)
    (show (1/2:ℝ) < 1 by norm_num)
  exact (lt_div_iff₀ hp |>.mp hk).not_ge ((hx.error hy n k (by simp)).trans
    (mul_le_mul_of_nonneg_left (hu _) (by positivity)))

theorem Names.unique (h : Names b s) (h' : Names b t) : s = t := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := h'
  rw [hx.unique hy]

theorem names_word (b : Word) : Names b.val (X b) := by
  let z := (read_exists shift_finite letterAt b).choose
  have h : Reads b.val z := by
    rw [← digit_shift b]
    exact (read_exists shift_finite letterAt b).choose_spec
  obtain ⟨M,_,hm⟩ := h.1.exists_maximal (Set.range_nonempty _)
  exact ⟨z,⟨⟨M,fun n => le_of_not_gt fun h => h.not_ge (hm (Set.mem_range_self n) h.le)⟩,
    h.2⟩,rfl⟩

/-- Under the discrepancy hypothesis, an elementary real can have only
non-eventually-periodic bounded expansions in these logarithms. -/
theorem never_repeats (hd : Discrepancy) (h : Names b t) (ht : (t : ℂ) ∈ Liouvillian) :
    ¬ Repeats b := by
  intro hi
  let w : Word := ⟨b,suffix_finite.mpr hi⟩
  have hh : t = X w := h.unique (names_word w)
  rw [hh] at ht
  exact outside hd w ht

end MathLab.LogCode

