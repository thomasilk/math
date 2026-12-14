module

public import MathLab.TwinMove

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- Scalar-free notation for a linear relation over an intermediate field. -/
theorem lin_iff :
    LinearIndependent K u ↔ ∀ T : Finset I, ∀ a : I → ℂ, (∀ i ∈ T, a i ∈ K) →
      ∑ i ∈ T, a i * u i = 0 → ∀ i ∈ T, a i = 0 := by
  rw [linearIndependent_iff']
  constructor
  · intro hl T a ha he
    let c (i : I) : K := if h : i ∈ T then ⟨a i,ha i h⟩ else 0
    have hc (i : I) (hi : i ∈ T) : (c i : ℂ) = a i := by simp [c,hi]
    have hu : ∑ i ∈ T, c i • u i = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) he
      intro i hi
      change (c i : ℂ) * u i = _
      rw [hc i hi]
    intro i hi
    rw [← hc i hi,hl T c hu i hi]
    rfl
  · intro hl T a he i hi
    exact Subtype.ext (hl T (fun j => (a j : ℂ)) (fun j _ => (a j).property) he i hi)

/-- A shortest new relation would have all its coefficient ratios in
the base. Normalize any one coefficient and differentiate. -/
theorem keep_by {B : IntermediateField ℚ ℂ}
    (move : ∀ x ∈ L, x ∉ B → ∃ d : Delta,
      (∀ a ∈ K, d a = 0) ∧ (∀ a ∈ L, d a ∈ L) ∧ d x = 1)
    (h : ∀ i, u i ∈ K) (hl : LinearIndependent B u) :
    LinearIndependent L u := by
  rw [lin_iff]
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T hkt ih =>
    intro a ha he
    by_cases h0 : a k = 0
    · rw [Finset.sum_insert hkt,h0,zero_mul,zero_add] at he
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact h0
      · exact ih a (fun i hi => ha i (Finset.mem_insert_of_mem hi)) he j hj
    let b (i : I) := (a k)⁻¹ * a i
    have hk' := ha k (Finset.mem_insert_self _ _)
    have hb (i : I) (hi : i ∈ insert k T) : b i ∈ L := mul_mem
      (L.inv_mem hk') (ha _ hi)
    have h1 : b k = 1 := inv_mul_cancel₀ h0
    have hh : ∑ i ∈ insert k T, b i * u i = 0 := by
      simp only [b,mul_assoc,← Finset.mul_sum,he,mul_zero]
    have hbase : ∀ i ∈ insert k T, b i ∈ B := by
      intro i hi
      by_contra hn
      obtain ⟨d,hdn,hup,hdi⟩ := move _ (hb i hi) hn
      have hdif : ∑ j ∈ insert k T, d (b j) * u j = 0 := by
        have d0 := congrArg d hh
        rw [map_sum,map_zero] at d0
        refine Eq.trans (Finset.sum_congr rfl ?_) d0
        intro j _
        rw [d.leibniz (b j) (u j),hdn _ (h j),smul_zero,zero_add,smul_eq_mul,mul_comm]
      rw [Finset.sum_insert hkt,h1,d.map_one_eq_zero,zero_mul,zero_add] at hdif
      have hn' : i ∈ T := (Finset.mem_insert.mp hi).resolve_left (by
        intro heq; subst i; exact hn (h1.symm ▸ one_mem B))
      exact zero_ne_one ((ih (fun j => d (b j)) (fun j hj =>
        hup _ (hb j (Finset.mem_insert_of_mem hj))) hdif i hn').symm.trans hdi)
    exact False.elim (zero_ne_one ((lin_iff.mp hl _ b hbase hh k
      (Finset.mem_insert_self _ _)).symm.trans h1))

theorem keep_linear (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (h : ∀ i, u i ∈ down K) (hl : LinearIndependent K u) :
    LinearIndependent (up K) u :=
  keep_by (fun _ hx hn => move_up r hd hk hx hn) h hl

end MathLab.Towers

