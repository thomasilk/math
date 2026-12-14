module

public import MathLab.WaveDirection

/-! Mix arbitrary positive orders and algebraic twists. Apart from signs,
the roots are algebraically independent over the field closed under
exponentials, all logarithms and taking algebraic numbers. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

variable {ι : Type} {z : ι → ℂ} {n : ι → ℕ}

theorem finite_mix [Finite ι] (hd : Discrepancy)
    (hz : ∀ i, Resonates (n i) (z i)) (hn : ∀ i, 0 < n i)
    (sep : ∀ i j, z i = z j ∨ z i = -z j → i = j) :
    AlgebraicIndependent Liouvillian z := by
  classical
  let a := fun i => slope (n i) (z i)
  have ha : ∀ i, Slope (z i) (a i) := fun i => (hz i).slope (hn i)
  have hi : Function.Injective a := by
    intro i j he
    have hg : gain (n i) (z i) = gain (n j) (z j) :=
      inv_injective (sub_right_inj.mp (show 1 - (gain (n i) (z i))⁻¹ = 1 - (gain (n j) (z j))⁻¹ from he))
    exact sep i j (gain_identifies hd (hz i) (hn i) (hz j) (hn j) hg).2
  let c : Coordinates z := {
    transform := diagonal a
    formula := diagonal_deriv ha
    full := diagonal_free hd ha hi (fun i => (hz i).1)
    onto := by
      intro v
      refine ⟨fun i => v i / a i, ?_⟩
      funext i
      rw [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, diagonal_apply, one_sub_mul,
        sub_sub_cancel, mul_div_cancel₀ _ ((hz i).slope_ne (hn i) hd)] }
  exact c.independent hd

theorem independent (hd : Discrepancy)
    (hz : ∀ i, Resonates (n i) (z i)) (hn : ∀ i, 0 < n i)
    (sep : ∀ i j, z i = z j ∨ z i = -z j → i = j) :
    AlgebraicIndependent Liouvillian z := by
  classical
  apply algebraicIndependent_of_finite_type
  intro S hs
  let := hs.to_subtype
  apply finite_mix (n := fun i : S => n i) hd (fun i => hz i) (fun i => hn i)
  exact fun i j he => Subtype.ext (sep i j he)

theorem index_unique (hd : Discrepancy) {x : ℂ} {a b : ℕ}
    (hx : Resonates a x) (ha : 0 < a) (hy : Resonates b x) (hb : 0 < b) : a = b := by
  obtain ⟨d,h⟩ := hd (AddMonoidHom.id ℂ)
  have he : d x - rate d x = x := h x
  have hu := hx.response ha d
  rw [he] at hu
  have hv := hy.response hb d
  rw [he] at hv
  exact (gain_identifies hd hx ha hy hb (mul_right_cancel₀ hx.1 (hu.symm.trans hv))).1

end MathLab.Waves

