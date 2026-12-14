import MathLab.FrameRealize
import MathLab.FrameAvoidance

/-! Integer multiplicities give the requested rational block widths exactly. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology
variable {a c m p w : ℝ} {M k l x y d t : ℕ}

theorem allocate {R e : ℚ} (hR : 0 ≤ (R:ℝ)) (hR' : (R:ℝ) ≤ 1) (he : 0 ≤ (e:ℝ))
    (hk : k ≤ M) (hl : l ≤ M) :
    ∃ x y d : ℕ, ∃ D : ℝ, 0 < D ∧ width M k x = (R:ℝ)*D ∧
      width M l y = (1-(R:ℝ))*D ∧ (d:ℝ) = (e:ℝ)*D := by
  obtain ⟨N,i,j,hN,_,hi,hj⟩ := many_common hR he 0
  have hi' : (i:ℝ) ≤ N := hi.le.trans (mul_le_of_le_one_left (Nat.cast_nonneg N) hR')
  have h₀ := Nat.choose_pos hk
  have h₁ := Nat.choose_pos hl
  refine ⟨i*M.choose l,(N-i)*M.choose k,j*M.choose k*M.choose l,
    (N:ℝ)*M.choose k*M.choose l,by positivity,?_,?_,?_⟩
  · simp only [width, Nat.cast_mul,hi]
    ring
  · simp only [width,Nat.cast_mul,Nat.cast_sub (show i ≤ N by exact_mod_cast hi'),hi]
    ring
  · rw [Nat.cast_mul,Nat.cast_mul,hj]
    ring

/-- Conditions stated solely in terms of block sizes and probabilities.
The full trace is h, and fp is the part in the forbidden block. -/
structure Model (a c m p : ℝ) (t : ℕ) (w R q u : ℝ) : Prop where
  pos : 0 < p
  block : 0 ≤ R
  block' : R ≤ 1
  visible : 0 ≤ q
  visible' : q ≤ 1
  hidden : 0 ≤ u
  hidden' : u ≤ 1
  mass : a*p ≤ R*q+(1-R)*u
  cap : R*q+(1-R)*u ≤ p
  loss : (1-R)*u ≤ (a-c)*p
  energy : R*q^2+(1-R)*u^2 ≤ m*p^2
  cover : R*(1-(1-q)^t) < w

theorem Model.convert {R q u D : ℝ} (H : Model a c m p t w R q u)
    (hM : 0 < M) (hD : 0 < D)
    (hx : width M k x = R*D) (hy : width M l y = (1-R)*D)
    (hd : (d:ℝ) = (p-(R*q+(1-R)*u))*D)
    (hk : (k:ℝ) = q*M) (hl : (l:ℝ) = u*M)
    {v : ℝ} (hsmall : R*(1-(1-v)^t) < w)
    (hmiss : (1-v)^t * (M.choose k : ℝ) ≤ ((M-t).choose k : ℝ)) :
    Fits a c m p t w M k l x y d := by
  have hsum : width M k x + width M l y = D := by rw [hx,hy]; ring
  have hc : (M:ℝ) ≠ 0 := by positivity
  have hq : fraction M k = q := by rw [fraction,hk,mul_div_cancel_right₀ _ hc]
  have hu : fraction M l = u := by rw [fraction,hl,mul_div_cancel_right₀ _ hc]
  refine ⟨hM,H.pos,hsum.symm ▸ hD,?_,?_,?_,?_,?_⟩
  · rw [hsum,hx,hy,hd,hq,hu]; ring
  · rw [hsum,hy,hu]
    linarith only [mul_le_mul_of_nonneg_right H.loss hD.le]
  · rw [hsum,hx,hy,hq,hu]
    linarith only [mul_le_mul_of_nonneg_right H.mass hD.le]
  · rw [hsum,hx,hy,hq,hu]
    linarith only [mul_le_mul_of_nonneg_right H.energy (sq_nonneg D)]
  · have hs : (1-v)^t * width M k x ≤ width (M-t) k x := by
      rw [width,width,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmiss (Nat.cast_nonneg x)
    rw [hsum,hx]
    rw [hx] at hs
    linarith only [mul_lt_mul_of_pos_right hsmall hD,hs]

end Stars.Two

end MathLab.Fill
