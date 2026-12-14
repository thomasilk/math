import MathLab.PoleIntertwine

/-! One factor of the scalar determinant corresponds to exactly one level of growth of the kernel at the selected eigenvalue. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

variable [CompleteSpace H] {a : ℂ}

theorem Step.shorten (s : Step T φ a x y u) (h : Quasi T) (n : ℕ) :
    room (off (add T φ x) a⁻¹) (n+1) ↔ room (off (add T φ y) a⁻¹) n := by
  cases n with
  | zero =>
    have hu : u ≠ 0 := by
      intro hz
      have hh := s.norm
      simp [hz] at hh
    exact iff_of_true (room_succ.mpr ⟨u,by rw [pow_one,s.hit],
      by rw [pow_zero,one_apply_eq_self]; exact hu⟩) (by intro j hj;omega)
  | succ n =>
    rw [room_succ,room_succ]
    constructor
    · rintro ⟨v,hv,hn⟩
      refine ⟨add T φ y v,?_,?_⟩
      · rw [s.intertwine]
        rw [pow_succ',mul_apply_eq_comp] at hv
        exact s.erase h hv
      · rw [s.intertwine]
        rw [pow_succ',mul_apply_eq_comp] at hn
        rw [pow_succ',mul_apply_eq_comp,pow_succ',mul_apply_eq_comp] at hv
        exact s.drop_nonzero _ hv hn
    rintro ⟨v,hv,hn⟩
    refine ⟨v,?_,?_⟩
    · rw [s.repeat,hv,map_zero]
    · rw [s.repeat]
      rw [pow_succ',mul_apply_eq_comp] at hv
      exact s.disjoint h hv hn

/-- Count a zero by the number of copies of its linear factor. -/
theorem analytic_count (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) (ha : a ≠ 0) (n : ℕ) :
    room (off (add T φ x) a⁻¹) n ↔
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, det T φ x z = (1-z*a⁻¹)^n * g z := by
  induction n generalizing x with
  | zero =>
    exact iff_of_true (by intro j hj;omega) ⟨_,entire h φ x, by simp⟩
  | succ n ih =>
    constructor
    · intro hr
      have hz := (off_entry h ha).mp (room_short hr (Nat.succ_pos n))
      obtain ⟨y,u,s⟩ := strip h hz
      obtain ⟨g,hg,he⟩ := (ih y).mp ((s.shorten h n).mp hr)
      exact ⟨g,hg,fun z => by rw [s.factor h,he,pow_succ',mul_assoc]⟩
    rintro ⟨g,hg,he⟩
    have hz : det T φ x a = 0 := by
      rw [he,mul_inv_cancel₀ ha,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul]
    obtain ⟨y,u,s⟩ := strip h hz
    rw [s.shorten h,ih]
    refine ⟨g,hg,?_⟩
    have hgc := hg.continuous
    apply congrFun
    apply Continuous.ext_on (dense_compl_singleton a) (entire h φ y).continuous
      (show Continuous (fun z : ℂ => (1-z*a⁻¹)^n * g z) by fun_prop)
    intro z hz'
    have hne : 1-z*a⁻¹ ≠ 0 := by
      rw [sub_ne_zero,← div_eq_mul_inv,ne_comm]
      exact mt (div_eq_one_iff_eq ha).mp (show z ≠ a from hz')
    have hu := he z
    rw [s.factor h,pow_succ',mul_assoc] at hu
    exact mul_left_cancel₀ hne hu

end MathLab.Pole
