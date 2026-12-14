module

public import MathLab.OuterFamily

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


namespace Point
variable {t : ℂ} (p w : Point t)

/-- A coordinate determines the whole normalized equation. -/
theorem unique_equation (hd : Discrepancy) : p.a = w.a ∧ p.b = w.b ∧ p.P = w.P := by
  have ht := p.outside_L hd
  have r := L_rigid hd
  have hk : Full L := tower_full
  obtain ⟨d,h,a,b,g⟩ :=
    (w.collapse hd (p.rigid_extend hd r hk ht) (extend_full L t) (mem_extend L t)).2
  have he : t = 0 + (1 : ℚ) • t := by simp
  have hh := (p.compare w hd r hk ht L.toSubmodule.zero_mem h one_ne_zero he g).1
  have hr : w.ratio = p.ratio := by
    rcases hh with h|h
    · exact h.2
    · norm_num at h
  have hu := p.same_ratio w hr
  have hv : w.v = p.v := by linear_combination w.total - p.total - hu
  have ha := mul_right_cancel₀ (exp_ne_zero t) (show p.a * exp t = w.a * exp t from hu.symm)
  have he' : exp (w.y - p.y) = p.b / w.b := by
    rw [exp_sub]
    exact (div_eq_div_iff (exp_ne_zero _) w.hb).mpr ((mul_comm _ _).trans hv)
  have hm : exp (w.y - p.y) ∈ Numbers := he'.symm ▸ Numbers.div_mem p.b_alg w.b_alg
  have hy : w.y - p.y ∈ L := (tower_complete.2 _).mpr (numbers_le hk hm)
  have hs : Over Numbers (w.P-p.P) := by
    obtain ⟨u,hu⟩ := w.alg
    obtain ⟨v,hv⟩ := p.alg
    exact ⟨u-v,by rw [Polynomial.map_sub,hu,hv]⟩
  have hp := (hs.mono (numbers_le hk)).eq_of_eval (Over.const hy) hk ht
    (by rw [eval_C,eval_sub];rfl)
  have hy' : w.y - p.y ∈ Numbers := by
    have h0 := hs.eval_mem Numbers.zero_mem
    rwa [hp,eval_C] at h0
  have hz : w.y - p.y = 0 := (numbers_rigid.domain hd _).mpr ⟨hy',hm⟩
  rw [hz,map_zero] at hp
  rw [hz,exp_zero] at he'
  have hb := (div_eq_one_iff_eq w.hb).mp he'.symm
  exact ⟨ha,hb,(sub_eq_zero.mp hp).symm⟩

end Point

end MathLab.Outer

