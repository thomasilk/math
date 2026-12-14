module

public import MathLab.RecoverMultiple

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {f : Curve K I} {r : I → ℤ} {d : ℤ} {A B : Motion K I} {W : Reports K I}
  {s : Finset K} {y : K}

/-- Expanding by one rank with a genuinely new fit of degree d costs at most d. -/
theorem increment_bound (hle : A.vectors ≤ B.vectors) (hr : B.rank = A.rank+1)
    (hv : f ∈ B.vectors) (hn : f ∉ A.vectors) (hf : f ∈ fits s W r d) :
    B.price s W r ≤ A.price s W r + d := by
  obtain ⟨a,ha⟩ := A.large s W r
  obtain ⟨b,hb⟩ := B.large s W r
  let n := (max a b-d).toNat
  have h₁ : a ≤ d+n := by unfold n; omega
  have h₂ : b ≤ d+n := by unfold n; omega
  have hi := many_more hle hv hn hf n
  rw [ha _ h₁,hb _ h₂,hr,Nat.cast_succ,add_mul,one_mul]
  omega

theorem extend_bound (h : atPoint y f ∉ A.plane y) (hf : f ∈ fits s W r d) :
    (A.extend f).price s W r ≤ A.price s W r + d :=
  increment_bound (A.subset_extend f) (Motion.extended_rank h) (A.new_direction f)
    (fun hv => h ⟨f,hv,rfl⟩) hf

/-- An inclusion of saturated systems at the same rank is equality.
This uses polynomial multiples and works over a finite base field. -/
theorem no_extension (h : A.vectors ≤ B.vectors) (hk : A.rank = B.rank) :
    A.vectors = B.vectors := by
  apply le_antisymm h
  intro f hf
  by_contra hn
  let R : Reports K I := ⊥
  let d : ℤ := ∑ i, ((f i).natDegree : ℤ)
  have hg : f ∈ fits ∅ R 0 d := by
    rw [mem_fits]
    refine ⟨fun i => Or.inr ?_, by simp⟩
    rw [Pi.zero_apply,add_zero]
    exact single_le_sum (f := fun i => ((f i).natDegree : ℤ))
      (fun j _ => by omega) (mem_univ i)
  obtain ⟨a,ha⟩ := A.large ∅ R 0
  obtain ⟨b,hb⟩ := B.large ∅ R 0
  let n := (max (max a b-d) (A.price ∅ R 0 - B.price ∅ R 0)).toNat
  have h₁ := ha (d+n) (by unfold n; omega)
  have h₂ := hb (d+n) (by unfold n; omega)
  rw [← hk] at h₂
  have hi := many_more h hf hn hg n
  have hl : A.price ∅ R 0 - B.price ∅ R 0 ≤ n := by unfold n; omega
  omega

end MathLab.Recovery


