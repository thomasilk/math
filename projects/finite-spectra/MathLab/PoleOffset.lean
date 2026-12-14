import MathLab.PoleDimension

/-! Translate a nonzero eigenvalue to zero. The translated base is injective, so each kernel chain has at most one new direction per level. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def off (S : H →L[ℂ] H) (b : ℂ) : H →L[ℂ] H := S - b • 1

@[simp] theorem off_apply (S : H →L[ℂ] H) (b : ℂ) (v : H) :
    off S b v = S v - b • v := rfl

theorem off_add (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) (b : ℂ) :
    off (add T φ x) b = add (off T b) φ x := by
  ext v
  rw [off_apply,feedback,feedback,off_apply]
  abel

theorem off_mem (S : H →L[ℂ] H) {b : ℂ} (hb : b ≠ 0) :
    room (off S b) 1 ↔ b ∈ eig S := by
  rw [room_succ]
  constructor
  · rintro ⟨v,hv,hn⟩
    rw [zero_add,pow_one,off_apply] at hv
    rw [pow_zero,one_apply_eq_self] at hn
    exact ⟨hb, Module.End.hasEigenvalue_of_hasEigenvector
      (x:=v) ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hv),hn⟩⟩
  rintro ⟨_,he⟩
  obtain ⟨v,hv,hn⟩ := he.exists_hasEigenvector
  have hh : S v = b • v := Module.End.mem_eigenspace_iff.mp hv
  exact ⟨v,by rw [zero_add,pow_one,off_apply,hh,sub_self],by rw [pow_zero,one_apply_eq_self]; exact hn⟩

variable [CompleteSpace H] {b a : ℂ}

theorem off_inj (h : Quasi T) (hb : b ≠ 0) : Function.Injective (off T b) := by
  intro u v he
  have hh : T (u-v) = b • (u-v) := by
    exact sub_eq_zero.mp (show off T b (u-v) = 0 by rw [map_sub,he,sub_self])
  by_contra hn
  exact h.no_nonzero_eigenvalue hb (Module.End.hasEigenvalue_of_hasEigenvector
    (x:=u-v) ⟨Module.End.mem_eigenspace_iff.mpr hh,sub_ne_zero.mpr hn⟩)

theorem off_entry (h : Quasi T) (ha : a ≠ 0) :
    room (off (add T φ x) a⁻¹) 1 ↔ det T φ x a = 0 :=
  (off_mem _ (inv_ne_zero ha)).trans (singular_iff h a).symm

theorem off_dim (h : Quasi T) (hb : b ≠ 0) (φ : H →L[ℂ] ℂ) (x : H) (n k : ℕ) :
    k ≤ Module.finrank ℂ (null (off (add T φ x) b) n) ↔
      k ≤ n ∧ room (off (add T φ x) b) k := by
  rw [off_add]
  exact dim_iff (off_inj h hb) φ x n k

end MathLab.Pole
