module

public import MathLab.WaveRound

/-! Sharpness in every prescribed pattern of powers. Given any target
shape, even a degenerate one, every sufficiently large scale permits a
joint realization with every rescaled edge strictly longer by less than ε. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Filter

variable {ι E F : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : ℕ}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem margins (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ a h : ℝ, 0 < a ∧ 0 < h ∧ (N:ℝ)*h ≤ a ∧ 2*a+h ≤ ε^2 := by
  let h := ε^2/((2:ℝ)*N+3)
  have hh : 0 < h := by unfold h;positivity
  have heq : ((2:ℝ)*N+3)*h = ε^2 := by
    exact mul_div_cancel₀ _ (by positivity)
  exact ⟨(N+1:ℝ)*h,h,by positivity,hh,by linarith,by linarith⟩

theorem shape (hd : Module.finrank ℝ E = 2*m+1) (hc : Fintype.card ι ≤ 2*m+2)
    (w : ι → F) (k : ι → ι → ℕ) (hs : ∀ i j, k i j = k j i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ z : ι → E, ∀ i j, i ≠ j →
      ballValue (k i j) (z i-z j) = 0 ∧ ‖w i-w j‖ < ‖z i-z j‖ / R ∧
        ‖z i-z j‖ / R < ‖w i-w j‖+ε := by
  classical
  obtain ⟨a,h,ha,hh,hcush,he⟩ := margins (Fintype.card ι) hε
  let L := fun i j => scaledLength (m+k i j) a ‖w i-w j‖
  have hu : ∀ᶠ R : ℝ in atTop, ∀ i j,
      ‖w i-w j‖ < L i j R ∧ L i j R < ‖w i-w j‖+ε ∧
      ‖w i-w j‖^2+2*a ≤ L i j R^2 ∧ L i j R^2 ≤ ‖w i-w j‖^2+2*a+h ∧
      evenPart (m+k i j) (2*I*↑(R*L i j R)) = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      round_one _ (norm_nonneg _) ha hh hε he
  filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with R hR hp
  let D := fun i j => if i = j then 0 else L i j R
  have hn : ∀ i j, 0 ≤ D i j := by
    intro i j
    unfold D
    split
    · exact le_rfl
    · exact (norm_nonneg _).trans (hR i j).1.le
  have hd' : ∀ i j, D i j = D j i := by
    intro i j
    unfold D L
    rw [hs i j,norm_sub_rev (w i),eq_comm (a := i)]
  have he' : ∀ i j, i ≠ j → ‖w i-w j‖^2+2*a ≤ D i j^2 ∧
      D i j^2 ≤ ‖w i-w j‖^2+2*a+h := by
    intro i j hij
    simp only [D,ite_eq_right hij]
    exact ⟨(hR i j).2.2.1,(hR i j).2.2.2.1⟩
  obtain ⟨v,hv⟩ := rounded (E := E) (by omega) w hh.le hcush hn (by simp [D]) hd' he'
  refine ⟨fun i => R • v i,fun i j hij => ?_⟩
  have hx : ‖R • v i - R • v j‖ = R*L i j R := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hv]
    simp [D,hij]
  rw [ball_test hd,hx,mul_div_cancel_left₀ _ hp.ne']
  exact ⟨(hR i j).2.2.2.2,(hR i j).1,(hR i j).2.1⟩

end MathLab.Waves

