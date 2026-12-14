import MathLab.FrameExact
import MathLab.FrameScaleMap

/-! The case of zero variance can be forced by taking two equal selection
probabilities and scaling the entire map. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
namespace Two


open Real
variable {a b c p w : ℝ} {t : ℕ}

theorem resize (ha : 0 < a) (hb : a ≤ b)
    (h : hard b (b-(a-c)) (b^2) p t w) : hard a c (a^2) p t w := by
  obtain ⟨G,S,E,iG,iF,iC,iS,jS,fS,iE,jE,fE,ρ,P,B,R,hρ,hP,hC,hD,hn,he,hR,hl,hu,hs⟩ := h
  have hb' := ha.trans_le hb
  let x := sqrt (a/b)
  have heq : x^2 = a/b := sq_sqrt (div_pos ha hb').le
  have he' : x^2*b = a := by rw [heq,div_mul_cancel₀ _ hb'.ne']
  have he₁ : x^2 ≤ 1 := heq.trans_le ((div_le_one hb').mpr hb)
  rw [sub_sub_cancel] at hR
  refine ⟨G,S,E,iG,iF,iC,iS,jS,fS,iE,jE,fE,ρ,P,x • B,R,hρ,hP,hC,hD,hn,he,hR,?_,?_,?_⟩
  · rw [LinearMap.comp_smul]
    exact scale_lower hl he' he₁
  · simp only [scale_overlap,← Finset.mul_sum]
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans_eq ?_
    rw [← he']
    ring
  · intro J hJ
    refine lt_of_le_of_lt ?_ (hs J hJ)
    apply Nat.cast_le.mpr
    apply Submodule.finrank_mono
    apply iSup₂_mono
    intro g _
    rw [LinearMap.comp_smul,LinearMap.comp_smul]
    exact scale_range R _ _

theorem uniform_model {p s q : ℚ} (ha : 0 < a) (hp : 0 < (p:ℝ))
    (hs : 0 ≤ (s:ℝ)) (hs' : (s:ℝ) ≤ 1)
    (hq : a*p ≤ (q:ℝ)) (hq' : (q:ℝ) ≤ 1) (hq'' : (q:ℝ) ≤ p)
    (hd : (1-(s:ℝ)) * q ≤ (a-c)*p)
    (hw : (s:ℝ)*(1-(1-(q:ℝ))^t) < w) :
    hard a c (a^2) p t w := by
  let b := (q:ℝ)/p
  have he : b*p = (q:ℝ) := div_mul_cancel₀ _ hp.ne'
  have hb : a ≤ b := (le_div_iff₀ hp).mpr hq
  have h₀ := (mul_pos ha hp).le.trans hq
  apply resize ha hb
  refine rational_model (R := s) (q := q) (u := q)
    ⟨hp,hs,hs',h₀,hq',h₀,hq',by linarith only [he],by linarith only [hq''],?_,?_,hw⟩
  · rwa [sub_sub_cancel]
  · rw [← mul_pow,he]
    linarith

end Two

end MathLab.Fill.Stars
