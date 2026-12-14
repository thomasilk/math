import MathLab.PoleAssign

/-! A single move from zero to a nonzero eigenvalue removes exactly one level from the zero chain. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

variable {a : ℂ}

theorem Step.product (s : Step T φ a x y u) (v : H) (n : ℕ) :
    ((add T φ y)^(n+1)) v = add T φ y (((add T φ x)^n) v) := by
  induction n generalizing v with
  | zero => rw [pow_one,pow_zero,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ _ (n+1),mul_apply_eq_comp,pow_succ (add T φ x) n,mul_apply_eq_comp,← ih,
      add_diff T φ x y v,show x-y = -(a⁻¹ • u) by rw [s.diff]; abel,
      map_add,map_smul,map_neg,map_smul]
    have hh : ((add T φ y)^(n+1)) u = 0 := by rw [pow_succ,mul_apply_eq_comp,s.kill,map_zero]
    rw [hh,smul_zero,neg_zero,smul_zero,add_zero]

theorem Step.scalar (s : Step T φ a x y u) (hin : Function.Injective T)
    (hv : add T φ y v = 0) : add T φ x v = a⁻¹ • v := by
  have he : v = (-φ v) • u := by
    apply hin
    rw [feedback] at hv
    rw [map_smul,s.next,neg_smul]
    exact eq_neg_of_add_eq_zero_left hv
  have hh : add T φ x u = a⁻¹ • u := sub_eq_zero.mp s.hit
  rw [he,map_smul,hh,smul_comm]

theorem Step.zero_levels (s : Step T φ a x y u) (hin : Function.Injective T) (n : ℕ) :
    room (add T φ x) n ↔ room (add T φ y) (n+1) := by
  cases n with
  | zero =>
    have hu : u ≠ 0 := by intro e; have hh := s.norm; simp [e] at hh
    exact iff_of_true (by intro j hj;omega) (room_succ.mpr
      ⟨u,by rw [pow_one,s.kill],by rw [pow_zero,one_apply_eq_self]; exact hu⟩)
  | succ n =>
    rw [room_succ,room_succ]
    constructor
    · rintro ⟨v,hv,hn⟩
      refine ⟨v,by rw [s.product,hv,map_zero],?_⟩
      rw [s.product]
      intro he
      rw [pow_succ',mul_apply_eq_comp,s.scalar hin he] at hv
      exact smul_ne_zero (inv_ne_zero s.nz) hn hv
    rintro ⟨v,hv,hn⟩
    rw [s.product] at hv
    let A := add T φ x
    refine ⟨v-a • A v,?_,?_⟩
    · have he : A ((A^(n+1)) v) = a⁻¹ • ((A^(n+1)) v) := s.scalar hin hv
      rw [map_sub,map_smul]
      change (A^(n+1)) v - a • (A^(n+1)) (A v) = 0
      rw [← mul_apply_eq_comp,← pow_succ,pow_succ' A (n+1),mul_apply_eq_comp,he,
        smul_inv_smul₀ s.nz,sub_self]
    intro he
    have hu := s.product (v - a • A v) n
    rw [he,map_zero,map_sub,map_smul,s.product (A v),← mul_apply_eq_comp (f:=add T φ x ^ n),
      ← pow_succ,hv,smul_zero,sub_zero] at hu
    exact hn hu

end MathLab.Pole
