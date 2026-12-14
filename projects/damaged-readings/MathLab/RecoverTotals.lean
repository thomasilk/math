module

public import MathLab.RecoverLoss

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ} {y : K} {m : ℕ}

/-- A symmetric margin to include every change in a pair of opposite shifts. -/
def covers (r : I → ℤ) (m : ℕ) := ∀ i, -(m:ℤ) ≤ r i ∧ r i ≤ m

omit [Fintype I] in
theorem covers.neg (h : covers r m) : covers (-r) m := by
  intro i
  have := h i
  rw [Pi.neg_apply]
  omega

def width (s : Finset K) (m : ℕ) := s.card + (m+m)

def total (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (m : ℕ) :=
  ∑ j ∈ range (width s m), finrank K (fiber s W r y (j-m))

def load (s : Finset K) (W : Reports K I) := ∑ x ∈ s, finrank K (W x)
def offset (r : I → ℤ) (m : ℕ) := ∑ i, ((m:ℤ)+r i).toNat

theorem load_pair (s : Finset K) (W : Reports K I) :
    load s W + load s (tests W) = s.card * Fintype.card I := by
  rw [load,load,← sum_add_distrib]
  calc
    _ = ∑ _x ∈ s, Fintype.card I := sum_congr rfl fun x _ => perp_dim (W x)
    _ = _ := by simp

theorem offset_pair (h : covers r m) :
    offset r m + offset (-r) m = (m+m) * Fintype.card I := by
  rw [offset,offset,← sum_add_distrib]
  have ht : ∀ i : I, ((m:ℤ)+r i).toNat + ((m:ℤ)+(-r) i).toNat = m+m := by
    intro i
    have := h i
    rw [Pi.neg_apply]
    omega
  simp_rw [ht]
  simp [Nat.mul_comm]

omit [Fintype I] in
theorem first_empty (h : covers r m) (s : Finset K) (W : Reports K I) :
    fits s W r (-(m:ℤ)-1) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  ext i : 1
  have hh := (mem_fits.mp hp).1 i
  rcases hh with h0|h0
  · exact h0
  · have := h i
    omega

theorem total_lower (h : covers r m) (s : Finset K) (y : K) (W : Reports K I) :
    load s W + offset r m ≤ total s W r y m := by
  have he := telescope s y W r (-(m:ℤ)) (width s m)
  rw [first_empty h, finrank_bot, add_zero] at he
  have hc := cost s W r ((width s m:ℤ)+ -(m:ℤ)-1)
  have hs : (∑ i, ((width s m:ℤ)+ -(m:ℤ)-1+r i+1).toNat) =
      s.card * Fintype.card I + offset r m := by
    have hh (i : I) : ((width s m:ℤ)+ -(m:ℤ)-1+r i+1).toNat = s.card + ((m:ℤ)+r i).toNat := by
      have := h i
      unfold width
      omega
    simp_rw [hh]
    rw [sum_add_distrib]
    simp only [sum_const,card_univ,smul_eq_mul,Nat.mul_comm (Fintype.card I),offset]
  rw [hs,← he] at hc
  unfold total load
  have hsum : (∑ j ∈ range (width s m), finrank K (fiber s W r y (j-m))) =
      ∑ j ∈ range (width s m), finrank K (fiber s W r y (j + -(m:ℤ))) :=
    sum_congr rfl fun j _ => by rw [sub_eq_add_neg]
  rw [hsum]
  omega

omit [Fintype I] in
theorem reverse_total (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (m : ℕ) :
    (∑ j ∈ range (width s m), finrank K
      (fiber s W r y ((s.card:ℤ)-1-(j-m)))) = total s W r y m := by
  unfold total
  rw [← sum_range_reflect (fun j => finrank K (fiber s W r y (j-m)))]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have ee : (s.card:ℤ)-1-((j:ℤ)-m) = ((↑(width s m-1-j)):ℤ)-m := by
    unfold width at *
    omega
  rw [ee]

theorem total_upper (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (m : ℕ) :
    total s W r y m + total s (tests W) (-r) y m ≤ width s m * Fintype.card I := by
  rw [← reverse_total s (tests W), total, ← sum_add_distrib]
  calc
    _ ≤ ∑ _j ∈ range (width s m), Fintype.card I := sum_le_sum fun _ _ => joint_rank (by omega)
    _ = _ := by simp

end MathLab.Recovery


