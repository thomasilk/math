module

public import MathLab.FieldDuality

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


/-- Every additive functional on the quotient by W occurs as a simultaneous
list of logarithmic derivatives, with *all* elements of A fixed. -/
theorem characters (hd : Discrepancy) (f : ℂ →ₗ[ℚ] ℂ)
    (hf : ∀ a ∈ W, f a = 0) :
    ∃ d : Delta, (∀ a ∈ A, d a = 0) ∧ ∀ a ∈ A, d (exp a) = f a * exp a := by
  obtain ⟨d,h⟩ := relative hd (-f) (fun _ hx => by
    rw [LinearMap.neg_apply, hf _ (elementary_W hx), neg_zero])
  have hk : ∀ a ∈ A, d.val a = 0 := by
    rintro a ⟨s,hs,hh⟩
    refine through_base d (hs.lock hd d (fun x hx => ?_)) hh
    rw [h, LinearMap.neg_apply, hf _ (hs.input_W hx), neg_zero]
  refine ⟨d.val,hk,fun a ha => ?_⟩
  have he := h a
  rw [hk _ ha, zero_sub, LinearMap.neg_apply, neg_inj] at he
  exact (div_eq_iff (exp_ne_zero a)).mp he

/-- Rational values make the differentiated coefficients elements of A again. -/
theorem distinguish (hd : Discrepancy) {x y : ℂ} (h : x - y ∉ W) :
    ∃ (d : Delta) (f : ℂ →ₗ[ℚ] ℚ), f x ≠ f y ∧
      (∀ a ∈ A, d a = 0) ∧ ∀ a ∈ A, d (exp a) = (f a : ℂ) * exp a := by
  obtain ⟨f,hn,hk⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨d,hd,he⟩ := characters hd ((Algebra.linearMap ℚ ℂ).comp f) (by
    intro a ha
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp (hk ha), map_zero])
  rw [map_sub] at hn
  exact ⟨d, f, sub_ne_zero.mp hn, hd, he⟩

/-- Different additive cosets modulo W yield linearly independent exponentials
over A. The proof removes one term by a logarithmic derivative. -/
theorem distinct_characters {ι : Type} {z : ι → ℂ} (hd : Discrepancy) (hz : ∀ i, z i ∈ A)
    (hi : ∀ i j, i ≠ j → z i - z j ∉ W) :
    LinearIndependent A (exp ∘ z) := by
  classical
  rw [linearIndependent_iff']
  intro T
  refine Finset.strongInductionOn T ?_
  · intro T ih c he i hiT
    by_cases hn : ∃ j ∈ T, j ≠ i
    · obtain ⟨j,hj,hji⟩ := hn
      obtain ⟨d,f,hf,hk,hv⟩ := distinguish hd (hi i j (Ne.symm hji))
      let b (k : ι) : A := c k * ((f (z k) : A) - (f (z j) : A))
      have hd' : ∑ k ∈ T, b k • (exp ∘ z) k = 0 := by
        have h1 := congrArg d he
        rw [map_sum,map_zero] at h1
        have h2 := congrArg (fun w : ℂ => w * (f (z j) : ℂ)) he
        change (∑ k ∈ T, c k • (exp ∘ z) k) * _ = 0 * _ at h2
        rw [Finset.sum_mul,zero_mul] at h2
        have h12 := congrArg₂ (· - ·) h1 h2
        rw [← Finset.sum_sub_distrib, sub_zero] at h12
        refine Eq.trans ?_ h12
        apply Finset.sum_congr rfl
        intro k _
        change (b k : ℂ) * exp (z k) =
          d ((c k : ℂ) * exp (z k)) - ((c k : ℂ) * exp (z k)) * _
        rw [d.leibniz, hv _ (hz k), hk _ (c k).property]
        have hcast : (b k : ℂ) = (c k : ℂ) * ((f (z k) : ℂ) - (f (z j) : ℂ)) := by
          change algebraMap A ℂ (b k) = _
          unfold b
          rw [map_mul,map_sub,map_ratCast,map_ratCast]
          rfl
        simp only [hcast, smul_eq_mul]
        ring
      have hb : ∑ k ∈ T.erase j, b k • (exp ∘ z) k = 0 := by
        have hsum := Finset.sum_erase_add T (fun k => b k • (exp ∘ z) k) hj
        have h0 : b j = 0 := by simp [b]
        rw [h0,zero_smul,add_zero,hd'] at hsum
        exact hsum
      have hbi := ih (T.erase j) (Finset.erase_ssubset hj) b hb i
        (Finset.mem_erase.mpr ⟨Ne.symm hji,hiT⟩)
      exact (mul_eq_zero.mp hbi).resolve_right (sub_ne_zero.mpr (by exact_mod_cast hf))
    · rw [Finset.sum_eq_single_of_mem i hiT] at he
      · exact (smul_eq_zero.mp he).resolve_right (exp_ne_zero _)
      · intro j hj hji
        exact (hn ⟨j,hj,hji⟩).elim

end MathLab.ClosedTuples

