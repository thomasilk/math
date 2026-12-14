module

public import MathLab.ProfilePlusOne

@[expose] public section
noncomputable section
namespace MathLab.ElPaths.Levels
open Function ExpCycle ClosedTuples LogCode Complex
variable {x y z : ℂ} {s t : ℝ} {i j k n m : ℕ} {a : ℕ → ℕ}

variable {K : IntermediateField ℚ ℂ} {M : Submodule ℚ ℂ}

/-- An irrational coefficient from the ground field creates a genuinely
new direction out of a value outside that field. -/
theorem out_of_span (hx : x ∉ K) (hr : y ∈ K) (hir : ∀ q : ℚ, y ≠ (q:ℂ))
    (hz : z ∈ K) :
    x*y-z ∉ K.toSubmodule ⊔ Submodule.span ℚ ({x} : Set ℂ) := by
  intro h
  obtain ⟨w,hw,v,hv,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨q,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [Rat.smul_def] at he
  have ht : x*(y-(q:ℂ)) = w+z := by linear_combination -he
  have hd := K.div_mem (K.add_mem hw hz) (K.sub_mem hr (rationals K q))
  rw [← ht,mul_div_cancel_right₀ _ (sub_ne_zero.mpr (hir q))] at hd
  exact hx hd

theorem fresh_exponential (hd : Discrepancy) (hm : Rigid M K)
    (hx : x ∉ K) (he : exp x ∈ K) (hr : y ∈ K)
    (hir : ∀ q : ℚ, y ≠ (q:ℂ)) (hz : z ∈ K) :
    exp (x*y-z) ∉ stage K.toSubmodule := by
  obtain ⟨f,d,hf,hM,h⟩ := separator hd (out_of_span hx hr hir hz)
  have kill : ∀ u ∈ stage K.toSubmodule, d u = 0 := hm.rise.kill d fun u hu => by
    rw [h,hM u (Submodule.mem_sup_left hu),Rat.cast_zero]
  have dk (u : ℂ) (hu : u ∈ K) : d u = 0 :=
    kill u (inside_stage (N := K.toSubmodule) hu)
  have dx : d x = 0 := by
    have hx' := h x
    rw [dk _ he,zero_div,sub_zero,hM x (Submodule.mem_sup_right
      (Submodule.subset_span (Set.mem_singleton x))),Rat.cast_zero] at hx'
    exact hx'
  intro hh
  have h1 := h (x*y-z)
  rw [kill _ hh,zero_div,sub_zero,map_sub,d.leibniz,dx,dk _ hr,dk _ hz] at h1
  apply hf
  exact Rat.cast_eq_zero (α := ℂ) |>.mp (by simpa using h1.symm)

end MathLab.ElPaths.Levels

