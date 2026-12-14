import MathLab.PoleOffset

/-! Deleting one occurrence of an eigenvalue shortens its single chain by one. These identities work directly in the Banach space. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

variable {a : ℂ}

theorem Step.hit (s : Step T φ a x y u) :
    off (add T φ x) a⁻¹ u = 0 := by
  rw [off_apply,s.lower,s.diff,sub_sub_cancel,sub_self]

theorem Step.range (s : Step T φ a x y u) (v : H) :
    off (add T φ x) a⁻¹ v = off (add T φ y) a⁻¹ v - (φ v * a⁻¹) • u := by
  rw [off_apply,off_apply,add_diff T φ x y v,
    show x-y = -(a⁻¹ • u) by rw [s.diff]; abel,smul_neg,smul_smul]
  abel

theorem Step.repeat (s : Step T φ a x y u) (v : H) (n : ℕ) :
    (off (add T φ x) a⁻¹ ^ (n+1)) v =
      (off (add T φ x) a⁻¹) ((off (add T φ y) a⁻¹ ^ n) v) := by
  induction n generalizing v with
  | zero => rw [pow_one,pow_zero,one_apply_eq_self]
  | succ n ih =>
    have hh : (off (add T φ x) a⁻¹ ^ (n+1)) u = 0 := by
      rw [pow_succ,mul_apply_eq_comp,s.hit,map_zero]
    rw [pow_succ _ (n+1),mul_apply_eq_comp,s.range v,map_sub,map_smul,
      hh,smul_zero,sub_zero,ih,pow_succ _ n,mul_apply_eq_comp]

theorem Step.intertwine (s : Step T φ a x y u) (v : H) (n : ℕ) :
    (off (add T φ y) a⁻¹ ^ n) (add T φ y v) =
      add T φ y ((off (add T φ x) a⁻¹ ^ n) v) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',pow_succ' (off (add T φ x) a⁻¹),mul_apply_eq_comp,
      mul_apply_eq_comp,ih,s.range,map_sub,map_smul,s.kill,smul_zero,sub_zero,
      off_apply,off_apply,map_sub,map_smul]

theorem Step.drop_nonzero (s : Step T φ a x y u) (v : H)
    (h2 : off (add T φ x) a⁻¹ (off (add T φ x) a⁻¹ v) = 0)
    (h1 : off (add T φ x) a⁻¹ v ≠ 0) : add T φ y v ≠ 0 := by
  intro hv
  have hh : off (add T φ x) a⁻¹ (off (add T φ y) a⁻¹ v) = 0 := by
    have hu := s.repeat v 1
    rw [pow_succ,pow_one,pow_one,mul_apply_eq_comp,h2] at hu
    exact hu.symm
  rw [off_apply (add T φ y),hv,zero_sub,map_neg,map_smul] at hh
  exact (smul_ne_zero (inv_ne_zero s.nz) h1) (neg_eq_zero.mp hh)

variable [CompleteSpace H]

theorem Step.erase (s : Step T φ a x y u) (h : Quasi T)
    (hv : off (add T φ x) a⁻¹ v = 0) : add T φ y v = 0 := by
  have hi := off_inj h (inv_ne_zero s.nz)
  have he : v = (-φ v) • u := by
    apply hi
    have hx := s.hit
    rw [off_add,feedback] at hv hx
    rw [s.norm,neg_one_smul,← sub_eq_add_neg,sub_eq_zero] at hx
    rw [map_smul,hx,neg_smul]
    exact eq_neg_of_add_eq_zero_left hv
  conv_lhs => rw [he,map_smul,s.kill,smul_zero]

theorem Step.disjoint (s : Step T φ a x y u) (h : Quasi T)
    (hv : off (add T φ y) a⁻¹ v = 0) (hn : v ≠ 0) :
    off (add T φ x) a⁻¹ v ≠ 0 := by
  intro hx
  rw [off_apply,s.erase h hx,zero_sub,neg_eq_zero] at hv
  exact smul_ne_zero (inv_ne_zero s.nz) hn hv

end MathLab.Pole
