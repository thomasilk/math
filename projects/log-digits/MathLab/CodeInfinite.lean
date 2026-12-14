module

public import MathLab.CodeMinimum

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {b : ℕ → ℕ} {B : ℝ} {x : ℕ → ℝ}

/-- n is a position and k is the number of digits to read. -/
def approx (b : ℕ → ℕ) (n : ℕ) : ℕ → ℝ
  | 0 => seed
  | k+1 => letter (b n) (approx b (n+1) k)

theorem approx_exp (b : ℕ → ℕ) (n k : ℕ) (h : seed ≤ approx b (n+1) k) :
    Real.exp (approx b n (k+1)) = approx b (n+1) k + (b n + 2 : ℝ) := by
  have hh := seed_spec.1.trans_le h
  rw [approx,letter,max_eq_left hh.le,Real.exp_log (by positivity)]

theorem approx_lower (b : ℕ → ℕ) (n k : ℕ) : seed ≤ approx b n k := by
  induction k generalizing n with
  | zero => exact le_rfl
  | succ k ih => exact first _ (ih _)

theorem approx_upper (hu : ∀ n, (b n : ℝ) ≤ B) (n k : ℕ) : approx b n k ≤ seed+B := by
  have hp := (Nat.cast_nonneg (α := ℝ) (b 0)).trans (hu 0)
  induction k generalizing n with
  | zero => simpa [approx]
  | succ k ih =>
    rw [← Real.exp_le_exp,approx_exp b n k (approx_lower _ _ _),Real.exp_add,seed_spec.2]
    nlinarith [seed_spec.1,Real.add_one_le_exp B,hu n,ih (n+1)]

def total (b : ℕ → ℕ) (n : ℕ) : ℝ := ⨆ k, approx b n k

theorem fits_total (hu : ∀ n, (b n : ℝ) ≤ B) : Fits b (total b) := by
  have hh (n k : ℕ) : approx b n k ≤ total b n :=
    le_ciSup (show BddAbove (Set.range (approx b n)) from
      ⟨seed+B,by rintro _ ⟨j,rfl⟩; exact approx_upper hu n j⟩) k
  have hl (n : ℕ) : seed ≤ total b n := hh n 0
  refine ⟨⟨seed+B,fun n => ciSup_le (approx_upper hu n)⟩,fun n => ?_⟩
  apply le_antisymm
  · apply ciSup_le
    rintro (_|k)
    · exact first _ (hl _)
    · exact (stretch _ (approx_lower _ _ _) (hh _ k)).1
  · have he : total b (n+1) ≤ Real.exp (total b n) - (b n + 2 : ℝ) := by
      apply ciSup_le
      intro k
      have h := Real.exp_le_exp.mpr (hh n (k+1))
      rwa [approx_exp b n k (approx_lower _ _ _),← le_sub_iff_add_le] at h
    have hp := seed_spec.1.trans_le (hl (n+1))
    rw [letter,max_eq_left hp.le,Real.log_le_iff_le_exp (by positivity)]
    exact le_sub_iff_add_le.mp he

theorem bounded_iff (b : ℕ → ℕ) :
    (∃! t, Names b t) ↔ ∃ B : ℝ, ∀ n, (b n : ℝ) ≤ B := by
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_⟩
    obtain ⟨C,hC⟩ := hx.bound
    refine ⟨Real.exp C,fun n => ?_⟩
    linarith [hx.exp n,hx.pos (n+1),Real.exp_le_exp.mpr (hC n)]
  · rintro ⟨B,hB⟩
    have h : Names b (total b 0) := ⟨_,fits_total hB,rfl⟩
    exact ⟨_,h,fun _ h' => h'.unique h⟩

theorem truncation (hu : ∀ n, (b n : ℝ) ≤ B) (n k : ℕ) :
    (seed+2)^k * (total b n - approx b n k) ≤ B := by
  have hx := fits_total hu
  have hh (n k : ℕ) : approx b n k ≤ total b n :=
    le_ciSup (show BddAbove (Set.range (approx b n)) from
      ⟨seed+B,by rintro _ ⟨j,rfl⟩; exact approx_upper hu n j⟩) k
  have hp := seed_spec.1
  induction k generalizing n with
  | zero =>
    have hh : total b n ≤ seed+B := ciSup_le (approx_upper hu n)
    rw [pow_zero,one_mul,approx]
    linarith
  | succ k ih =>
    rw [pow_succ,mul_assoc,hx.read n,approx]
    exact (mul_le_mul_of_nonneg_left (stretch _ (approx_lower _ _ _) (hh (n+1) k)).2
      (by positivity)).trans (ih _)

end MathLab.LogCode

