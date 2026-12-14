import MathLab.PoleVisible
import MathLab.PoleBalance

/-! The last nonzero reading moves by one step, even when the kernel at zero is large. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

variable {a : ℂ}

theorem Step.read (s : Step T φ a x y u) (v : H) (i : ℕ) :
    φ (((add T φ y)^(i+1)) v) =
      φ (((add T φ x)^(i+1)) v) - a⁻¹ * φ (((add T φ x)^i) v) := by
  rw [s.product, pow_succ' (add T φ x) i,mul_apply_eq_comp,
    add_diff T φ x y,show x-y = -(a⁻¹ • u) by rw [s.diff]; abel,
    map_add,map_smul,map_neg,map_smul,s.norm,smul_eq_mul,smul_eq_mul]
  ring

theorem Step.back (s : Step T φ a x y u) (v : H) (i : ℕ) :
    φ (((add T φ x)^i) (v-a • add T φ x v)) = -a * φ (((add T φ y)^(i+1)) v) := by
  rw [map_sub,map_smul,← mul_apply_eq_comp,← pow_succ,map_sub,map_smul,
    smul_eq_mul,s.read]
  have ha := s.nz
  field_simp
  ring

theorem Step.pull (s : Step T φ a x y u) (hv : ends (add T φ y) v) :
    ends (add T φ x) (v-a • add T φ x v) := by
  obtain ⟨k,hk⟩ := hv
  let A := add T φ x
  let B := add T φ y
  have he : B ((A^k) v) = 0 := by
    rw [show B ((A^k) v) = (B^(k+1)) v from (s.product v k).symm]
    exact lift_kill hk (Nat.le_succ k)
  have hu : A ((A^(k+1)) v) = a⁻¹ • ((A^(k+1)) v) := by
    have hh : A ((A^k) v) = φ ((A^k) v) • (x-y) :=
      (add_diff T φ x y _).trans (by rw [show (add T φ y) ((A^k) v) = 0 from he,zero_add])
    have hi : A u = a⁻¹ • u := sub_eq_zero.mp s.hit
    rw [pow_succ',mul_apply_eq_comp,hh,show x-y = -(a⁻¹ • u) by rw [s.diff]; abel,
      map_smul,map_neg,map_smul,hi,smul_comm (a⁻¹) (φ _)]
    simp only [smul_neg]
  refine ⟨k+1,?_⟩
  change (A^(k+1)) (v-a • A v) = 0
  rw [map_sub,map_smul,← mul_apply_eq_comp,← pow_succ,pow_succ' A (k+1),
    mul_apply_eq_comp,hu,smul_inv_smul₀ s.nz,sub_self]

theorem Step.visible (s : Step T φ a x y u) (n : ℕ) :
    available (add T φ x) φ n ↔ available (add T φ y) φ (n+1) := by
  cases n with
  | zero =>
    have hu : ((add T φ y)^1) u = 0 := by rw [pow_one,s.kill]
    exact iff_of_true (by intro j hj;omega) (available_succ.mpr
      ⟨u,⟨1,hu⟩,by simp [s.norm],fun i hi => by rw [lift_kill hu hi,map_zero]⟩)
  | succ n =>
    rw [available_succ,available_succ]
    constructor
    · rintro ⟨v,⟨k,hk⟩,hn,ht⟩
      refine ⟨v,⟨k+1,by rw [s.product,hk,map_zero]⟩,?_,?_⟩
      · rw [s.read,ht _ (Nat.lt_succ_self _),zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero s.nz) hn)
      rintro (_|i) hi
      · omega
      rw [s.read,ht _ (by omega),ht _ (by omega),mul_zero,sub_zero]
    rintro ⟨v,hv,hn,ht⟩
    refine ⟨_,s.pull hv,?_,fun i hi => ?_⟩
    · rw [s.back]
      exact mul_ne_zero (neg_ne_zero.mpr s.nz) hn
    rw [s.back,ht _ (by omega),mul_zero]

end MathLab.Pole
