module

public import MathLab.CodeInfinite
public import MathLab.CodeContinuum

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


/-- The actual digit and the intended residue. -/
def Carries (m : ℕ) (a b : ℕ → ℕ) : Prop := ∀ n, b n % m = a n

/-- The gain of the exponential over a nonnegative distance on this interval. -/
theorem gain (hs : seed ≤ s) (hst : s ≤ t) :
    3*(t-s) ≤ Real.exp t - Real.exp s := by
  have h1 : 3 ≤ Real.exp s := by
    linarith [seed_bounds.1,seed_spec.2,Real.exp_le_exp.mpr hs]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t-s)) (Real.exp_pos s).le
  rw [← Real.exp_add,sub_add_cancel] at h
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hst)]

theorem dropped (hx : Fits a x) : Fits (fun i => a (i+1)) (fun i => x (i+1)) := by
  obtain ⟨C,hC⟩ := hx.bound
  exact ⟨⟨C,fun n => hC _⟩,fun n => hx.read _⟩

/-- Coordinatewise order of streams implies order of values at every position.
An inequality in the other direction would grow without bound. -/
theorem mono (hx : Fits a x) (hy : Fits b y) (hab : ∀ n, a n ≤ b n) (i : ℕ) :
    x i ≤ y i := by
  by_contra! he
  have h (k : ℕ) : 2^k * (x i-y i) ≤ x (i+k)-y (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 0 < 2^k * (x i-y i) := mul_pos (by positivity) (sub_pos.mpr he)
      have hg := gain (hy.min (i+k)) (sub_nonneg.mp (hp.le.trans ih))
      have ha : (a (i+k) : ℝ) ≤ b (i+k) := by exact_mod_cast hab (i+k)
      rw [hx.exp,hy.exp] at hg
      rw [show i+k.succ=i+k+1 by omega,pow_succ',mul_assoc]
      linarith
  obtain ⟨C,hC⟩ := hx.bound
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (C/(x i-y i)) (show (1:ℝ) < 2 by norm_num)
  linarith [(div_lt_iff₀ (sub_pos.mpr he)).mp hk,h k,hC (i+k),hy.pos (i+k)]

theorem rigid_order (hx : Fits a x) (hy : Fits b y) (hab : ∀ n, a n ≤ b n) (he : x 0 = y 0) :
    a = b := by
  have h (n : ℕ) (hn : x n = y n) : x (n+1) = y (n+1) ∧ a n = b n := by
    have h1 : (a n : ℝ) ≤ b n := by exact_mod_cast hab n
    have h2 := mono hx hy hab (n+1)
    have h3 := hx.exp n
    rw [hn,hy.exp] at h3
    have he' : (a n : ℝ) = b n := by linarith
    exact ⟨by linarith,by exact_mod_cast he'⟩
  have eq (n : ℕ) : x n = y n := by
    induction n with
    | zero => exact he
    | succ n ih => exact (h n ih).1
  exact funext fun n => (h n (eq n)).2

theorem Carries.le (ha : Carries m a b) (n : ℕ) : a n ≤ b n := by
  rw [← ha n]
  exact Nat.mod_le _ _

theorem lower (hx : Names a s) (hy : Names b t) (ha : Carries m a b) : s ≤ t := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  exact mono hx hy ha.le 0

theorem at_edge (hx : Names a s) (hy : Names b s) (ha : Carries m a b) : a = b := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,h0⟩ := hy
  exact rigid_order hx hy ha.le h0.symm

end MathLab.LogCode.Residue

