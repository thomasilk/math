module

public import MathLab.BlockPowers

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


theorem identify (d : Delta) {x y : ℂ} (hx : x ≠ 0) (hxy : x ≠ y)
    (h : d x = -x^2) (g : d y = -y^2) (v : I → ℂ) (hv : ∀ i, d (v i) = -(v i)^2)
    (b : I → ℚ) (he : x - y = ∑ i, b i • v i) : ∃ i, x = v i := by
  let w (i : Option I) : ℂ := i.elim y v
  let c (i : Option I) : ℚ := i.elim 1 b
  have hw (i : Option I) : d (w i) = -(w i)^2 := by
    cases i with
    | none => exact g
    | some i => exact hv i
  have hu : x = ∑ i, c i • w i := by
    rw [Fintype.sum_option]
    change x = (1 : ℚ) • y + ∑ i, b i • v i
    rw [one_smul,← he]
    abel
  obtain ⟨i,hi⟩ := equal_of_rates d hx h w hw c hu
  cases i with
  | none => exact (hxy hi).elim
  | some i => exact ⟨i,hi⟩

/-- When the numerators are rational constants, equality of nonzero
logarithmic rates is the same as rational proportionality. -/
theorem proportional (d : Delta) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hn : d x ≠ 0) {a b : ℚ} (ha : d x = a) (hb : d y = b)
    (h : d x / x = d y / y) : ∃ c : ℚ, x = c • y := by
  have hh := (div_eq_div_iff hx hy).mp h
  have hu : d y ≠ 0 := left_ne_zero_of_mul (hh ▸ mul_ne_zero hn hy)
  refine ⟨a/b,?_⟩
  rw [Rat.smul_def,Rat.cast_div,← ha,← hb,div_mul_eq_mul_div]
  exact (eq_div_iff hu).mpr ((mul_comm _ _).trans hh.symm)

def apart (x y : ℂ) : Prop := ∀ c : ℚ, x ≠ c • y

theorem apart.symm {x y : ℂ} (h : apart x y) (hy : y ≠ 0) : apart y x := by
  intro c he
  have hc : c ≠ 0 := by
    rintro rfl
    simp [hy] at he
  exact h c⁻¹ (by rw [he,inv_smul_smul₀ hc])

theorem diff_rate (d : Delta) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : apart x y)
    (hn : d x ≠ 0) (ha : ∃ a : ℚ, d x = a) (hb : ∃ b : ℚ, d y = b)
    (v : I → ℂ) (hv : ∀ i, v i ≠ 0) (hd : ∀ i, ∃ c : ℚ, d (v i) = c)
    (b : I → ℚ) (he : d x / x - d y / y = ∑ i, b i • (d (v i) / v i)) :
    ∃ i, ∃ c : ℚ, x = c • v i := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  have h0 : d x / x ≠ d y / y := by
    intro h1
    obtain ⟨c,hc⟩ := proportional d hx hy hn hr hs h1
    exact h c hc
  have h1 (i : I) : d (d (v i) / v i) = -(d (v i) / v i)^2 := by
    obtain ⟨c,hc⟩ := hd i
    exact rate_law d (hv i) (by rw [hc,Outer.kill_rat])
  obtain ⟨i,hi⟩ := identify d (div_ne_zero hn hx) h0
    (rate_law d hx (by rw [hr,Outer.kill_rat])) (rate_law d hy (by rw [hs,Outer.kill_rat]))
    (fun i => d (v i) / v i) h1 b he
  obtain ⟨c,hc⟩ := hd i
  exact ⟨i,proportional d hx (hv i) hn hr hc hi⟩

end MathLab.Blocks

