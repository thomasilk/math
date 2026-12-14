module

public import MathLab.RecoverDimension

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ} {y : K}

/-- Inserting a forced zero at y. -/
def shift (I : Type) (y : K) : Curve K I →ₗ[K] Curve K I :=
  LinearMap.mulLeft K (fun _ => (X - C y))

omit [Fintype I] in
theorem atPoint_shift (x y : K) (f : Curve K I) :
    atPoint x (shift I y f) = (x-y) • atPoint x f := by
  ext i
  change Polynomial.eval x ((X - C y) * f i) = (x-y) * (f i).eval x
  simp

omit [Fintype I] in
theorem shift_inj (I : Type) (y : K) : Injective (shift I y) := by
  intro f g h
  exact funext fun i => mul_left_cancel₀ (X_sub_C_ne_zero y) (congrFun h i)

theorem shift_bound {p : K[X]} {y : K} {m : ℤ} :
    within ((X-C y) * p) m ↔ within p (m-1) := by
  by_cases h : p = 0
  · simp [h,within]
  rw [within, or_iff_right (mul_ne_zero (X_sub_C_ne_zero y) h),
    natDegree_mul (X_sub_C_ne_zero y) h,natDegree_X_sub_C,within,or_iff_right h]
  omega

omit [Fintype I] in
theorem shift_kernel (s : Finset K) (y : K) :
    fits s W r d ⊓ LinearMap.ker (atPoint y) =
      (fits (s.erase y) W r (d-1)).map (shift I y) := by
  have iff (g : Curve K I) : shift I y g ∈ fits s W r d ↔ g ∈ fits (s.erase y) W r (d-1) := by
    rw [mem_fits,mem_fits]
    apply and_congr
    · refine forall_congr' fun i => ?_
      change within ((X-C y)*g i) _ ↔ _
      rw [shift_bound,show d+r i-1 = d-1+r i by omega]
    · constructor
      · intro hg x hx
        have he := hg x (mem_erase.mp hx).2
        rw [atPoint_shift,Submodule.smul_mem_iff _ (sub_ne_zero.mpr (mem_erase.mp hx).1)] at he
        exact he
      · intro hg x hx
        rw [atPoint_shift]
        by_cases h : x = y
        · rw [h,sub_self,zero_smul]
          exact (W y).zero_mem
        · exact (W x).smul_mem _ (hg x (mem_erase.mpr ⟨h,hx⟩))
  ext f
  rw [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · rintro ⟨hf,he⟩
    have hd : ∀ i, X - C y ∣ f i :=
      fun i => dvd_iff_isRoot.mpr (congrFun he i)
    choose g hg using hd
    have heq : shift I y g = f := funext fun i => (hg i).symm
    exact ⟨g,(iff g).mp (heq.symm ▸ hf),heq⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨(iff g).mpr hg,by rw [atPoint_shift,sub_self,zero_smul]⟩

theorem loss (s : Finset K) (y : K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    finrank K (window s W r y d) + finrank K (fits (s.erase y) W r (d-1)) = finrank K (fits s W r d) := by
  have hc := restriction_rank (fits s W r d) (atPoint y)
  rw [shift_kernel s y, ← (Submodule.equivMapOfInjective (shift I y) (shift_inj I y) _).finrank_eq] at hc
  exact hc

/-- The missing directions exactly compensate the possible drop in the
rank of the raw evaluation at a reported point. -/
theorem difference (s : Finset K) (y : K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    finrank K (fiber s W r y d) + finrank K (fits s W r (d-1)) = finrank K (fits s W r d) := by
  have ha := loss s y W r d
  have hb := loss s y W r (d-1)
  have hc := loss (s.erase y) y W r (d-1)
  rw [erase_idem] at hc
  have hd := Submodule.finrank_sup_add_finrank_inf_eq
    (window s W r y d) (window (s.erase y) W r y (d-1))
  rw [overlap] at hd
  unfold fiber
  omega

theorem uniform_rank (s : Finset K) (y z : K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    finrank K (fiber s W r y d) = finrank K (fiber s W r z d) :=
  Nat.add_right_cancel ((difference s y W r d).trans (difference s z W r d).symm)

theorem telescope (s : Finset K) (y : K) (W : Reports K I) (r : I → ℤ) (d : ℤ) (n : ℕ) :
    (∑ j ∈ range n, finrank K (fiber s W r y (j+d))) + finrank K (fits s W r (d-1)) =
      finrank K (fits s W r (n+d-1)) := by
  induction n with
  | zero => rw [range_zero, sum_empty, Nat.cast_zero, zero_add, zero_add]
  | succ n ih =>
    rw [sum_range_succ,add_comm _ (finrank K (fiber _ _ _ _ _)),add_assoc,ih,
      Nat.cast_succ, show (n:ℤ)+1+d-1=n+d by omega,difference]

end MathLab.Recovery


