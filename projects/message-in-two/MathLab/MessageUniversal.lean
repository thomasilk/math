module

public import MathLab.MessageLift

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


/-- The positive solution of exp R = R+k+2. -/
def R (k : ℕ) := total (fun _ => k) 0

theorem R_full (k : ℕ) : Fits (fun _ => k) (fun _ => R k) := by
  have hx := fits_total (b := fun _ => k) (B := (k:ℝ)) (fun _ => le_rfl)
  have he : total (fun _ => k) 0 = total (fun _ => k) 1 :=
    congrFun (hx.unique (dropped hx)) 0
  exact ⟨⟨R k,fun _ => le_rfl⟩,fun _ => show R k = letter k (R k) from by
    exact (hx.read 0).trans (congrArg (letter k) he.symm)⟩

theorem R_pos (k : ℕ) : 0 < R k := (R_full k).pos 0

theorem R_spec (k : ℕ) : Real.exp (R k) = R k + (k+2 : ℝ) := (R_full k).exp 0

theorem R_le (k : ℕ) (ht : 0 < t) :
    R k ≤ t ↔ (k+2 : ℝ) ≤ Real.exp t - t := by
  constructor
  · rintro h
    rcases h.eq_or_lt with rfl|hh
    · linarith [R_spec k]
    · linarith [exp_sub_lt (R_pos k) hh,R_spec k]
  · intro h
    by_contra! hn
    linarith [exp_sub_lt ht hn,R_spec k]

theorem le_R (k : ℕ) (ht : 0 < t) :
    t ≤ R k ↔ Real.exp t - t ≤ (k+2 : ℝ) := by
  constructor
  · rintro h
    rcases h.eq_or_lt with rfl|hh
    · linarith [R_spec k]
    · linarith [exp_sub_lt ht hh,R_spec k]
  · intro h
    by_contra! hn
    linarith [exp_sub_lt (R_pos k) hn,R_spec k]

def AllWords (m : ℕ) (t : ℝ) :=
  ∀ a : ℕ → ℕ, (∀ i, a i < m) → ∃ b, Names b t ∧ Carries m a b

theorem every (hm : 0 < m) : AllWords m t ↔ R (m-1) ≤ t := by
  constructor
  · intro h
    obtain ⟨b,hb,hd⟩ := h (fun _ => m-1) (fun _ => by omega)
    exact lower ⟨_,R_full (m-1),rfl⟩ hb hd
  · intro h a ha
    have hx := fits_total (b := a) (B := (m:ℝ)) (fun i => by exact_mod_cast (ha i).le)
    apply (lift_iff hm ha (show Names a (total a 0) from ⟨_,hx,rfl⟩)).mpr
    exact (mono hx (R_full (m-1)) (fun i => by have := ha i; omega) 0).trans h

theorem threshold (hm : 0 < m) (ht : 0 < t) :
    AllWords m t ↔ (m+1:ℝ) ≤ Real.exp t - t := by
  rw [every hm, R_le _ ht,Nat.cast_sub hm,Nat.cast_one]
  ring_nf

theorem four (hm : 0 < m) : AllWords m 2 ↔ m ≤ 4 := by
  have h : 7 < Real.exp 2 ∧ Real.exp 2 < 8 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    constructor <;> nlinarith [Real.exp_one_lt_d9,Real.exp_one_gt_d9]
  rw [threshold hm (by norm_num)]
  constructor
  · intro h'
    have : (m:ℝ) < 5 := by linarith
    have : m < 5 := by exact_mod_cast this
    omega
  · intro h'
    have : (m:ℝ) ≤ 4 := by exact_mod_cast h'
    linarith

end MathLab.LogCode.Residue

