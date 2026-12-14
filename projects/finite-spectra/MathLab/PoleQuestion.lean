import MathLab.PoleAssign
import MathLab.DelayPair
import MathLab.DelayRotate

/-! For a quasinilpotent operator the existence question of Tcaciuc can equivalently allow finitely many nonzero spectral points. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

theorem power_inj (hin : Function.Injective T) (n : ℕ) : Function.Injective (T^n) := by
  induction n with
  | zero => rw [pow_zero]; exact Function.injective_id
  | succ n ih =>
    intro x y he
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp] at he
    exact ih (hin he)

theorem nonzero_center (hin : Function.Injective T) (hx : x ≠ 0) (ho : over T φ x y) :
    y ≠ 0 := by
  intro he
  subst y
  obtain ⟨_,k,hk⟩ := ho
  have hh : add T φ 0 = T := by ext v; simp
  rw [atLevel,hh,sub_zero] at hk
  exact hx (power_inj hin k (hk.trans (map_zero _).symm))

theorem middle_of_kernel (hi : ¬FiniteDimensional ℂ H) (h : ¬Function.Injective T) :
    ¬NoMiddle T := by
  intro hm
  obtain ⟨u,v,he,hn⟩ := Function.not_injective_iff.mp h
  exact hm.no_eigenvector hi (sub_ne_zero.mpr hn) 0 (by rw [map_sub,he,sub_self,zero_smul])

variable [CompleteSpace H]

theorem fixed_functional (h : Quasi T) (hin : Function.Injective T)
    (φ : H →L[ℂ] ℂ) :
    (∃ x : H, x ≠ 0 ∧ (spectrum ℂ (add T φ x)).Finite) ↔
      ∃ y : H, y ≠ 0 ∧ Quasi (add T φ y) := by
  constructor
  · rintro ⟨x,hx,hf⟩
    obtain ⟨y,hy⟩ := finite_center h φ x ((finite_spectrum h _ _).mp hf)
    exact ⟨y,nonzero_center hin hx hy,hy.1⟩
  rintro ⟨y,hy,hq⟩
  exact ⟨y,hy,(finite_spectrum h _ _).mpr (center_finite h
    (y:=y) ⟨hq,0,by simp [atLevel]⟩)⟩

theorem version (h : Quasi T) (hi : ¬FiniteDimensional ℂ H) :
    (∃ F : H →L[ℂ] H, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 ∧
      (spectrum ℂ (T+F)).Finite) ↔
    ∃ F : H →L[ℂ] H, Module.rank ℂ (LinearMap.range F.toLinearMap) = 1 ∧
      Quasi (T+F) := by
  constructor
  · rintro ⟨F,hr,hf⟩
    by_cases hin : Function.Injective T
    · obtain ⟨x,φ,hx,hp,rfl⟩ := rank_one_representation hr
      obtain ⟨y,hy,hq⟩ := (fixed_functional h hin φ).mp ⟨x,hx,hf⟩
      exact ⟨φ.smulRight y,Delay.rank_one hy hp,hq⟩
    obtain ⟨x,φ,hx,hp,hm⟩ := Delay.from_middle (middle_of_kernel hi hin)
    refine ⟨φ.smulRight x,Delay.rank_one hx hp,h.add_of_zero ?_⟩
    intro z
    rw [response,Delay.silent h hm,mul_zero]
  rintro ⟨F,hr,hq⟩
  obtain ⟨x,φ,hx,hp,rfl⟩ := rank_one_representation hr
  exact ⟨φ.smulRight x,hr,(finite_spectrum h _ _).mpr (center_finite h
    (y:=x) ⟨hq,0,by simp [atLevel]⟩)⟩

end MathLab.Pole
