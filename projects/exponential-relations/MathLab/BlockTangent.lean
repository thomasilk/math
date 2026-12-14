module

public import MathLab.BlockNoLog
public import MathLab.BlockTranslate

@[expose] public section
noncomputable section
namespace MathLab.Blocks
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {M : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}


namespace Form
variable (p : Form I)

/-- The part of a logarithmic speed dictated by the algebraic curve. -/
def speed (d : Delta) (i : I) := d (p.z i) + d (p.a i) / p.a i

theorem two_speeds {d : Delta} {i j : I} (hij : i ≠ j) {n m : ℤ} (hm : m ≠ 0)
    (h : (n : ℂ) * p.speed d i - (m : ℂ) * p.speed d j = 0) : d p.t = 0 := by
  let g (k : I) : ℚ := (if i = k then (n : ℚ) else 0) - (if j = k then (m : ℚ) else 0)
  let z := ∑ k, g k • p.z k
  let a := p.a i ^ n * p.a j ^ (-m)
  have hn1 := zpow_ne_zero n (p.nz i)
  have hn2 := zpow_ne_zero (-m) (p.nz j)
  have he : d (-z) = d a / a := by
    have h0 : z = (n : ℂ) * p.z i - (m : ℂ) * p.z j := by
      simp [z,g,sub_smul,Finset.sum_sub_distrib,ite_smul,Rat.smul_def]
    have h1 : d a / a = d (p.a j ^ (-m)) / p.a j ^ (-m) +
        d (p.a i ^ n) / p.a i ^ n := sub_eq_iff_eq_add.mp (product_rate d hn1 hn2)
    rw [h0,map_neg,map_sub,d.leibniz,d.leibniz,h1,Rates.zpow_rate _ (p.nz i),
      Rates.zpow_rate _ (p.nz j),Int.cast_neg]
    simp only [d.map_intCast,smul_eq_mul]
    unfold speed at h
    linear_combination -h
  have hz : d (-z) = 0 := Rates.no_exact (p.transcendent p.k)
    (sums_alg p.curve g).neg ((Rates.alg_zpow (p.coeff i) _).mul
      (Rates.alg_zpow (p.coeff j) _)) (mul_ne_zero hn1 hn2) he
  rw [map_neg,neg_eq_zero] at hz
  by_contra ht
  have h2 := p.independent (full_constants d) ht g hz j
  simp [g,hij,hm] at h2

/-- A vector of rational speeds would have a nonzero integral
annihilator. No such vector occurs except the zero vector. -/
theorem rational_still (d : Delta) (h : ∀ i, ∃ c : ℚ, p.speed d i = c) :
    ∀ i, p.speed d i = 0 := by
  choose a ha using h
  intro i
  by_contra hn
  have hu : a i ≠ 0 := fun he => hn (by rw [ha,he,Rat.cast_zero])
  obtain ⟨j,hj⟩ := p.different i
  obtain ⟨n,m,hm,h0⟩ := Rates.integers (b := a j) hu
  have ht := p.two_speeds (d := d) (n := n) hj hm (by rw [ha,ha];exact h0)
  exact hn (by rw [speed,p.moves ht,p.fixed_coeff ht,zero_div,add_zero])

end Form

end MathLab.Blocks

