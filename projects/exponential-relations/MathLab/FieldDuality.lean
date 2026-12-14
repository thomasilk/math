module

public import MathLab.FieldRelations

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


variable {ι : Type} {z : ι → ℂ} {M : Submodule ℚ ℂ} {B : IntermediateField ℚ ℂ}

/-- Clearing denominators and exponentiating a rational affine relation. -/
theorem Products.independent (h : Products B (exp ∘ z)) (hb : ∀ a ∈ M, exp a ∈ B) :
    IndependentMod M z := by
  rw [independentMod_iff]
  intro T m hm j hj
  let c : B := ⟨_,hb _ hm⟩
  let r (i : ι) := (m i).toNat
  let s (i : ι) := (-m i).toNat
  have he : (∏ i ∈ T, (exp ∘ z) i ^ r i) =
      (c : ℂ) * ∏ i ∈ T, (exp ∘ z) i ^ s i := by
    have hu : ∏ i ∈ T, (exp ∘ z) i ^ s i ≠ (0 : ℂ) :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (exp_ne_zero _))
    apply (div_eq_iff hu).mp
    change _ = exp (∑ i ∈ T, m i • z i)
    rw [← Finset.prod_div_distrib, exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    have hi : (r i : ℤ) - s i = m i := by unfold r s; omega
    rw [zsmul_eq_mul, exp_int_mul, ← hi, zpow_sub₀ (exp_ne_zero _), zpow_natCast,
      zpow_natCast]
    rfl
  have hh := h T r s c he j hj
  unfold r s at hh
  omega

/-- A product identity also gives an integer relation modulo M. -/
theorem IndependentMod.products (h : IndependentMod M z) (hb : ∀ a, exp a ∈ B → a ∈ M) :
    Products B (exp ∘ z) := by
  intro T r s c he j hj
  let m (i : ι) : ℤ := r i - (s i : ℤ)
  have hc : exp (∑ i ∈ T, m i • z i) = (c : ℂ) := by
    rw [exp_sum]
    have hu : ∏ i ∈ T, (exp ∘ z) i ^ s i ≠ (0 : ℂ) :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (exp_ne_zero _))
    refine Eq.trans ?_ ((div_eq_iff hu).mpr he)
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold m
    rw [zsmul_eq_mul, exp_int_mul, zpow_sub₀ (exp_ne_zero _), zpow_natCast, zpow_natCast]
    rfl
  have hv := independentMod_iff.mp h T m (hb _ (hc ▸ c.property)) j hj
  unfold m at hv
  omega

/-- Logarithms in the large field have only the dependencies seen by
affine rational equations with constants in the small field. -/
theorem log_iff (hd : Discrepancy) (hz : ∀ i, exp (z i) ∈ A) :
    AlgebraicIndependent Liouvillian z ↔ IndependentMod Liouvillian.toSubmodule z :=
  ⟨affine, logarithm_independent hd hz⟩

/-- The equivalent multiplicative test works on the arguments of the logarithms. -/
theorem log_products_iff (hd : Discrepancy) (hz : ∀ i, exp (z i) ∈ A) :
    AlgebraicIndependent Liouvillian z ↔ Products Liouvillian (exp ∘ z) := by
  rw [log_iff hd hz]
  exact ⟨fun h => h.products (fun a => (Liouvillian_complete.2 a).mpr),
    fun h => h.independent (fun a => (Liouvillian_complete.2 a).mp)⟩

/-- The dual classification for exponentials of elements of A. -/
theorem exp_iff (hd : Discrepancy) (hz : ∀ i, z i ∈ A) :
    AlgebraicIndependent A (exp ∘ z) ↔ IndependentMod W z :=
  ⟨fun h => (products_of_independent h).independent (fun _ hx => hx),
    exponential_independent hd hz⟩

theorem exp_products_iff (hd : Discrepancy) (hz : ∀ i, z i ∈ A) :
    AlgebraicIndependent A (exp ∘ z) ↔ Products A (exp ∘ z) :=
  ⟨products_of_independent, fun h => (exp_iff hd hz).mpr (h.independent (fun _ hx => hx))⟩

end MathLab.ClosedTuples

