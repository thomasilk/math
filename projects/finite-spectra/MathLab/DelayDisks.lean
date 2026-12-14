import MathLab.DelayGrowth
import MathLab.DelayJet

/-! Use a disk of radius R with R^d = L q. Only the power T^(d q) has to be small. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

theorem choose_radius {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 < L)
    (A : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∃ R : ℝ, max 1 A < R ∧ R^d = L*q := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop ((max 1 A)^d/L))] with q hq
  let R : ℝ := (L*q)^((d:ℝ)⁻¹)
  have he : R^d = L*q := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  refine ⟨R,?_,he⟩
  have hp := (div_lt_iff₀ hL).mp hq
  by_contra! h
  have hr : 0 ≤ R := by unfold R; positivity
  have ht := pow_le_pow_left₀ hr h d
  linarith

theorem on_disks (hd : 0 < d) (h : lowerRate (T^d) ≠ ⊤)
    (φ : H →L[ℂ] ℂ) (x : H) : Disks d (test T φ x) := by
  intro ε hε A
  let r := (lowerRate (T^d)).toReal + 1
  let L := 1/(2*r)
  have hr : 1 ≤ r := by unfold r; linarith [ENNReal.toReal_nonneg (a := lowerRate (T^d))]
  have hr0 : 0 < r := by linarith
  have hl : 0 < L := by unfold L; positivity
  have hlr : L*r ≤ 1/2 := by unfold L; field_simp; exact le_rfl
  have hl1 : L ≤ 1 := by unfold L; exact (div_le_one (by linarith)).mpr (by linarith)
  let B := (d:ℝ)/L
  let C := max 1 ‖T‖
  let D := 2 * ‖φ‖ * ‖x‖ + ‖(1:ℂ)‖
  let M := D*C*B*(d+1).factorial / (ε/(4*B))^(d+1)
  have hB : 1 ≤ B := by
    exact (one_le_div hl).mpr (hl1.trans (by exact_mod_cast hd))
  have hC : 1 ≤ C := le_max_left _ _
  have hD : 1 ≤ D := by unfold D; rw [norm_one]; exact le_add_of_nonneg_left (by positivity)
  have ht : (lowerRate (T^d)).toReal < r := lt_add_one _
  obtain ⟨q,⟨R,hR,he⟩,hp⟩ := lowerRate.disks h ht hl hlr
    (choose_radius hd hl (max A M))
  have hr1 := (le_max_left _ _).trans_lt hR
  have hR0 : 0 < R := by linarith
  have ha := (le_max_right _ _).trans_lt hR
  let N := d*q
  have hN : (N:ℝ) = B*R^d := by
    unfold B N
    rw [he, Nat.cast_mul]
    field_simp
  have hrN : R ≤ (N:ℝ) := by
    rw [hN]
    calc
      _ = R^1 := (pow_one _).symm
      _ ≤ R^d := pow_le_pow_right₀ hr1.le hd
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hB
  have hb : R^N * ‖T^N‖ ≤ 1/2 := by unfold N; rwa [pow_mul, he, pow_mul]
  have hn := hr1.le.trans hrN
  refine ⟨R, (le_max_left _ _).trans_lt ha, fun z hz => ?_⟩
  have hu := (quasi_of_pow (lowerRate.finite_quasi h)).disk hr1.le hC
    (le_max_right _ _) hb z hz.le
  have hu' : ‖U T z‖ ≤ 2*N * (C*(N:ℝ))^N :=
    hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hC) hR0.le)
      (mul_le_mul_of_nonneg_left hrN (zero_le_one.trans hC)) N) (by positivity))
  rw [test, norm_sub_rev]
  refine (observation_bound hn hC le_rfl φ x 1 z (hz.le.trans hrN) hu').trans ?_
  exact growing hD hC hε (zero_lt_one.trans_le hB) hR0 hn hN
    ((le_max_right _ _).trans ha.le)

end MathLab.Delay
