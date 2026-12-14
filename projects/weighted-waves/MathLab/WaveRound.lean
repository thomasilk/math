module

public import MathLab.WaveLift

/-! A deterministic choice, so equal target lengths with the same power
stay equal. The error fits in any prescribed positive window once the scale is large. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Filter

def pick (n : ℕ) (u : ℝ) : ℝ := (find_root n (abs_nonneg u)).choose

theorem pick_spec (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u < pick n u ∧ pick n u ≤ u+(n+2 : ℝ)*Real.pi ∧ evenPart n (2*I*pick n u) = 0 := by
  have he := (find_root n (abs_nonneg u)).choose_spec
  change |u| < pick n u ∧ pick n u ≤ |u|+(n+2 : ℝ)*Real.pi ∧ evenPart n (2*I*pick n u) = 0 at he
  rwa [abs_of_nonneg hu] at he

theorem pick_between (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : u < v) :
    ∀ᶠ R : ℝ in atTop, u < pick n (R*u)/R ∧ pick n (R*u)/R < v ∧
      evenPart n (2*I*↑(R*(pick n (R*u)/R))) = 0 := by
  have hp := sub_pos.mpr hv
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (((n+2 : ℝ)*Real.pi)/(v-u))] with R hR h
  have h' := (div_lt_iff₀ hp).mp h
  obtain ⟨hl,hh,hz⟩ := pick_spec n (mul_nonneg hR.le hu)
  rw [lt_div_iff₀ hR,div_lt_iff₀ hR,mul_div_cancel₀ _ hR.ne']
  exact ⟨by linarith, by linarith,hz⟩

def scaledLength (n : ℕ) (a t R : ℝ) := pick n (R*Real.sqrt (t^2+2*a)) / R

theorem round_one (n : ℕ) {a h t ε : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hh : 0 < h)
    (hε : 0 < ε) (he : 2*a+h ≤ ε^2) :
    ∀ᶠ R : ℝ in atTop, let L := scaledLength n a t R
      t < L ∧ L < t+ε ∧ t^2+2*a ≤ L^2 ∧ L^2 ≤ t^2+2*a+h ∧
        evenPart n (2*I*↑(R*L)) = 0 := by
  let u := Real.sqrt (t^2+2*a)
  let v := Real.sqrt (t^2+2*a+h)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : u < v := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hl : t < u := by
    rw [← sq_lt_sq₀ ht hu,Real.sq_sqrt (by positivity)]
    linarith
  have hr : v ≤ t+ε := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  filter_upwards [pick_between n hu hv] with R hR
  obtain ⟨h₁,h₂,hz⟩ := hR
  have hy := hu.trans h₁.le
  have h₃ := (sq_le_sq₀ hu hy).mpr h₁.le
  have h₄ := (sq_le_sq₀ hy (Real.sqrt_nonneg _)).mpr h₂.le
  rw [Real.sq_sqrt (by positivity)] at h₃ h₄
  exact ⟨hl.trans h₁,h₂.trans_le hr,h₃,h₄,hz⟩

end MathLab.Waves

