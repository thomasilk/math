import MathLab.PoleShorten
import MathLab.PoleClassify

/-! Read the algebraic multiplicity of a nonzero eigenvalue from every kernel of its translated powers. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

variable [CompleteSpace H] {a : ℂ} {p q : ℂ[X]}

/-- The factor 1 - z/a has been removed from the determinant. -/
theorem Step.deflate (s : Step T φ a x y u) (h : Quasi T)
    (he : ∀ z, det T φ x z = det T φ v z * p.eval z)
    (hp : p = (X-C a)*q) :
    ∀ z, det T φ y z = det T φ v z * (C (-a)*q).eval z := by
  apply congrFun
  have hc := (entire h φ v).continuous
  apply Continuous.ext_on (dense_compl_singleton a) (entire h φ y).continuous
    (show Continuous (fun z : ℂ => det T φ v z * (C (-a)*q).eval z) by fun_prop)
  intro z hz
  have hn : z - a ≠ 0 := sub_ne_zero.mpr (show z ≠ a from hz)
  have hez := he z
  rw [s.factor h,hp,eval_mul,eval_sub,eval_X,eval_C] at hez
  change det T φ y z = det T φ v z * (C (-a)*q).eval z
  rw [eval_mul,eval_C]
  apply mul_left_cancel₀ hn
  have ha := s.nz
  field_simp at hez
  linear_combination -hez

theorem poly_count (h : Quasi T) (hv : Quasi (add T φ v)) (ha : a ≠ 0)
    (he : ∀ z, det T φ x z = det T φ v z * p.eval z) (n : ℕ) :
    room (off (add T φ x) a⁻¹) n ↔ n ≤ rootMultiplicity a p := by
  induction n generalizing x p with
  | zero => exact iff_of_true (by intro j hj;omega) (Nat.zero_le _)
  | succ n ih =>
    have hp : p ≠ 0 := by
      intro hz
      have hh := he 0
      simp only [hz,det_zero,eval_zero,mul_zero,one_ne_zero] at hh
    by_cases hz : p.IsRoot a
    · obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hz
      have hq0 : q ≠ 0 := fun eq => hp (by rw [hq,eq,mul_zero])
      have hx : det T φ x a = 0 := by rw [he,IsRoot.def.mp hz,mul_zero]
      obtain ⟨y,u,s⟩ := strip h hx
      have hprod : (X-C a)*q ≠ 0 := hq ▸ hp
      have hc : C (-a) * q ≠ 0 := mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr ha)) hq0
      rw [s.shorten h,ih (s.deflate h he hq),rootMultiplicity_mul hc,rootMultiplicity_C,
        zero_add,hq,rootMultiplicity_mul hprod,rootMultiplicity_X_sub_C_self]
      omega
    · have hnot : ¬ room (off (add T φ x) a⁻¹) 1 := by
        rw [off_entry h ha,he]
        exact mul_ne_zero ((center_iff h).mp hv a) hz
      rw [rootMultiplicity_eq_zero hz]
      exact iff_of_false (fun hr => hnot (room_short hr (Nat.succ_pos n))) (by omega)

theorem dimensions (h : Quasi T) (hv : Quasi (add T φ v))
    (he : ∀ z, det T φ x z = det T φ v z * p.eval z) {b : ℂ} (hb : b ≠ 0) (n : ℕ) :
    Module.finrank ℂ (null (off (add T φ x) b) n) =
      min n (rootMultiplicity b⁻¹ p) := by
  apply eq_of_forall_le_iff
  intro k
  rw [off_dim h hb,le_min_iff]
  simpa only [inv_inv] using and_congr_right (a:=k ≤ n)
    (fun _ => poly_count h hv (inv_ne_zero hb) he k)

end MathLab.Pole
