import MathLab.FrameOptimalRate

/-! Recover the limiting rate from strict rates. There are finitely
many candidate subsets, so a bound survives passage to the endpoint. -/
noncomputable section
namespace MathLab.Fill
open Real

open Filter Topology
variable {a c m r : ℝ}

theorem flat_rate (hc : 0 < c) (hle : c ≤ a) : rate a c (a^2) = c/a := by
  have ha := hc.trans_le hle
  simp only [rate,sub_self,zero_mul,zero_add,sqrt_zero,add_zero]
  field_simp

theorem rate_pos (hc : 0 < c) (hle : c ≤ a) (hm : a^2 ≤ m) : 0 < rate a c m := by
  rcases hm.eq_or_lt with he|hl
  · rw [← he,flat_rate hc hle]; exact div_pos hc (hc.trans_le hle)
  exact (sharp_rate hc hle hl).1.fraction

theorem pass_limit {I : Type*} [Finite I] {g : I → ℝ} {P : I → Prop} {f : ℝ → ℝ}
    (hr : 0 < r) (hf : ContinuousAt f r)
    (h : ∀ s, 0 < s → s < r → ∃ i, P i ∧ f s ≤ g i) :
    ∃ i, P i ∧ f r ≤ g i := by
  by_contra! hbad
  have hall : ∀ᶠ s in 𝓝 r, ∀ i, P i → g i < f s := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : P i
    · exact (continuousAt_const.eventually_lt hf (hbad i hi)).mono fun _ hz _ => hz
    · exact Eventually.of_forall fun _ h' => (hi h').elim
  obtain ⟨l,u,⟨hl,hu⟩,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hall
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hl hr)
  obtain ⟨i,hi,hg⟩ := h s ((le_max_right ..).trans_lt hs) hs'
  exact (not_lt.mpr hg) (hh ⟨(le_max_left ..).trans_lt hs,hs'.trans hu⟩ i hi)

theorem close_rate {I : Type*} [Finite I] {g : I → ℝ} {P : I → Prop} {f : ℝ → ℝ}
    (hc : 0 < c) (hle : c ≤ a) (hm : a^2 ≤ m) (hf : ContinuousAt f (rate a c m))
    (h : ∀ s, AdmissibleRate a c m s → s ≤ rate a c m → ∃ i, P i ∧ f s ≤ g i) :
    ∃ i, P i ∧ f (rate a c m) ≤ g i := by
  rcases hm.eq_or_lt with he|hl
  · subst m
    apply pass_limit (rate_pos hc hle le_rfl) hf
    intro s hs hs'
    apply h s _ hs'.le
    rw [flat_rate hc hle] at hs'
    have ha := hc.trans_le hle
    exact ⟨hc,hle,hs,hs'.trans_le ((div_le_one ha).mpr hle),(lt_div_iff₀ ha).mp hs',
      by rw [sub_self,mul_zero]; exact sq_nonneg _⟩
  exact h _ (sharp_rate hc hle hl).1 le_rfl

end MathLab.Fill
