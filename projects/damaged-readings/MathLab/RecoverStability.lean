module

public import MathLab.RecoverAnswers
public import MathLab.RecoverMiddle

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W U : Reports K I} {A B : Space K I} {r : I → ℤ} {y : K}

theorem missing_zero : missing A B = 0 ↔ A ≤ B := by
  constructor
  · intro h
    have hd := restore A B
    rw [h,zero_add] at hd
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left hd)
  · intro h
    unfold missing
    rw [inf_eq_left.mpr h,Nat.sub_self]

theorem distance_zero : distance A B = 0 ↔ A = B := by
  rw [distance,Nat.add_eq_zero_iff,missing_zero,missing_zero]
  exact le_antisymm_iff.symm

/-- Total discrepancy in the reports, counted in dimensions. -/
def changes (s : Finset K) (W U : Reports K I) :=
  ∑ a ∈ s, distance (W a) (U a)

theorem compare_levels (s : Finset K) (y : K) (W U : Reports K I) (r : I → ℤ)
    (t : Finset ℤ) :
    (∑ d ∈ t, distance (fiber s W r y d) (fiber s U r y d)) ≤ changes s W U := by
  let m := (∑ i, (r i).natAbs) + (∑ d ∈ t, d.natAbs) + 1
  have hc : covers r m := by
    intro i
    have hh := single_le_sum (f := fun j => (r j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold m
    omega
  let j (d : ℤ) := (d+m).toNat
  have hp (d : ℤ) (hd : d ∈ t) : (j d : ℤ)-m = d ∧ j d ∈ range (width s m) := by
    have hh := single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hd
    rw [mem_range]
    unfold j m width
    omega
  have hinj : Set.InjOn j t := by
    intro d hd e he hh
    exact (hp d hd).1.symm.trans ((congrArg (fun i : ℕ => (i:ℤ)-m) hh).trans (hp e he).1)
  have hsub : t.image j ⊆ range (width s m) := by
    intro a ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    exact (hp d hd).2
  refine le_trans ?_ (contract hc s y W U)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [sum_image hinj]
  exact le_of_eq (sum_congr rfl fun d hd => by rw [(hp d hd).1])

theorem stable (s : Finset K) (y : K) (W U : Reports K I) (r : I → ℤ) (t : Finset ℤ) :
    (t.filter fun d => fiber s W r y d ≠ fiber s U r y d).card ≤ changes s W U := by
  refine le_trans ?_ (compare_levels s y W U r t)
  rw [card_filter]
  refine sum_le_sum fun d _ => ?_
  split
  · next h => exact Nat.one_le_iff_ne_zero.mpr (mt distance_zero.mp h)
  · exact Nat.zero_le _

theorem shared (t : Finset ℤ) (ha : ∀ d ∈ t, fiber s W r y d = A)
    (hb : ∀ d ∈ t, fiber s U r y d = B) :
    t.card * distance A B ≤ changes s W U := by
  refine le_trans ?_ (compare_levels s y W U r t)
  have he : t.card * distance A B = ∑ _d ∈ t, distance A B := by simp
  rw [he]
  exact sum_le_sum fun d hd => by rw [ha d hd,hb d hd]

theorem persists (t : Finset ℤ) (ha : ∀ d ∈ t, fiber s W r y d = A)
    (hh : changes s W U < t.card) :
    explains s U r y A ∧ ∀ V, explains s U r y V → finrank K V = finrank K A → V = A := by
  have he : explains s U r y A := by
    rw [classification]
    by_contra! hn
    have hm : (t.filter fun d => fiber s W r y d ≠ fiber s U r y d) = t := by
      exact filter_eq_self.mpr fun d hd => by rw [ha d hd]; exact (hn d).symm
    have hx := stable s y W U r t
    rw [hm] at hx
    exact hh.not_ge hx
  exact ⟨he,fun _ hv h => unique hv he h⟩

end MathLab.Recovery

