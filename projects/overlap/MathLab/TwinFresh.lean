module

public import MathLab.TwinLedger

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


variable {p : ℕ → Call} {S : Set ℕ}

/-- A call uses a direction outside the old span. -/
def Fresh (M : Submodule ℚ ℂ) (p : ℕ → Call) (S : Set ℕ) : Prop :=
  ∀ i ∈ S, (p i).z ∉ directions M p (prior S i)

def signals (p : ℕ → Call) (S : Set ℕ) (i : S) := (p i).z
def answers (p : ℕ → Call) (S : Set ℕ) (i : S) := (p i).answer

theorem fresh_of_independent (h : IndependentMod M (signals p S)) :
    Fresh M p S := by
  intro i hi hn
  obtain ⟨g,hg,he⟩ := h.assign (fun j => if j.val = i then 1 else 0)
  have hh : directions M p (prior S i) ≤ g.ker := by
    apply sup_le (fun _ ha => LinearMap.mem_ker.mpr (hg _ ha))
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (he ⟨j,hj.1⟩).trans (ite_eq_right (Nat.ne_of_lt hj.2))
  have h0 := LinearMap.mem_ker.mp (hh hn)
  have h1 := he ⟨i,hi⟩
  exact zero_ne_one (h0.symm.trans (h1.trans (ite_eq_left rfl)))

theorem Fresh.independent (h : Fresh M p S) : IndependentMod M (signals p S) := by
  unfold IndependentMod
  rw [linearIndependent_iff']
  intro T m he i hi
  by_contra hn
  let U := T.filter (fun a => m a ≠ 0)
  have hu : U.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let k := U.max' hu
  obtain ⟨hk,h0⟩ := Finset.mem_filter.mp (show k ∈ U from U.max'_mem hu)
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_le_ker_of_notMem (h k.val k.property)
  have hw : (∑ j ∈ T, m j • signals p S j) ∈ M := by
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sum]
    simpa only [map_smul,Function.comp_apply] using he
  have hm := LinearMap.mem_ker.mp (hf0 (initial M p (prior S k) hw))
  rw [map_sum,Finset.sum_eq_single_of_mem k hk] at hm
  · rw [map_smul,smul_eq_mul] at hm
    exact hf ((mul_eq_zero.mp hm).resolve_left h0)
  · intro j hj hjk
    rw [map_smul]
    by_cases hm : m j = 0
    · rw [hm,zero_smul]
    have hj' : j < k := lt_of_le_of_ne
      (U.le_max' j (Finset.mem_filter.mpr ⟨hj,hm⟩)) hjk
    have hc : signals p S j ∈ directions M p (prior S k) :=
      direction M p (i := j.val) ⟨j.property,hj'⟩
    rw [LinearMap.mem_ker.mp (hf0 hc),smul_zero]

end MathLab.Towers

