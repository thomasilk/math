import MathLab.PeakSum

/-!
Geometric samples of waves with signed coefficients. Regardless of
relations between frequencies, any sufficiently long block contains
a late sample converging back to the phases of any one initial sample.
-/
noncomputable section
namespace MathLab.Sampling
open Real Filter Topology

/-- In a sequence of integer intervals with lengths 0,1,2,... choose
samples in a subsequence of intervals returning to the phases at k.
We require the samples to tend to infinity as well. -/
theorem block_return (g : ℕ → ℝ) (b : ℝ) (k : ℕ) (N : ℕ → ℕ) :
    ∃ j v : ℕ → ℕ, Tendsto v atTop atTop ∧
      (∀ᶠ n in atTop, N (j n) ≤ v n ∧ v n ≤ N (j n) + j n) ∧
      ∀ i, Tendsto (fun n => phase (g i) (log (b ^ v n))) atTop
        (𝓝 (phase (g i) (log (b ^ k)))) := by
  let u (n : ℕ) := N n + n
  let z (n i : ℕ) := phase (g i) (log (b ^ u n))
  let B : Set (ℕ → ℂ) := Set.univ.pi fun _ => Metric.sphere 0 1
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hz (n : ℕ) : z n ∈ B := fun i _ => by simp [z]
  obtain ⟨a, ha, f, hf, hs⟩ := hc.tendsto_subseq hz
  let m (n : ℕ) := n + u (f n)
  let j (n : ℕ) := f (m n)
  let v (n : ℕ) := u (j n) - u (f n) + k
  have hj (n : ℕ) : n + u (f n) ≤ j n := hf.id_le _
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n (u (f n))) tendsto_id
  have hu (n : ℕ) : u (f n) ≤ u (j n) :=
    (Nat.le_add_left _ _).trans ((hj n).trans (Nat.le_add_left _ _))
  refine ⟨j, v, tendsto_atTop_mono ?_ tendsto_id, ?_, ?_⟩
  · intro n
    have hn := hj n
    change n ≤ _
    unfold v
    unfold u at hn ⊢
    omega
  · filter_upwards [eventually_ge_atTop k] with n hn
    have hn' := hj n
    have hn'' : n ≤ f n := hf.id_le _
    unfold v
    unfold u at hn' ⊢
    omega
  intro i
  have h₁ : Tendsto (fun n => z (f n) i) atTop (𝓝 (a i)) :=
    (tendsto_pi_nhds.mp hs) i
  have h₂ : Tendsto (fun n => z (j n) i) atTop (𝓝 (a i)) := h₁.comp hm
  have hne : a i ≠ 0 := by
    have hh := ha i (Set.mem_univ _)
    simp only [Metric.mem_sphere, dist_zero_right] at hh
    exact norm_ne_zero_iff.mp (by rw [hh]; norm_num)
  have he := (h₂.div h₁ hne).mul_const (phase (g i) (log (b ^ k)))
  rw [div_self hne, one_mul] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply, z, log_pow, v, Nat.cast_add, Nat.cast_sub (hu n),
    add_mul, sub_mul, phase_add, phase_sub]

theorem signed_return {c g : ℕ → ℝ} (hc : Summable (fun i => |c i|))
    {v : ℕ → ℝ} {a : ℝ} (h : ∀ i, Tendsto (fun n => phase (g i) (log (v n))) atTop
      (𝓝 (phase (g i) (log a)))) :
    Tendsto (fun n => oscillation g c (v n)) atTop (𝓝 (oscillation g c a)) := by
  let f (n i : ℕ) := (c i : ℂ) * phase (g i) (log (v n))
  have hlim (i : ℕ) : Tendsto (fun n => f n i) atTop
      (𝓝 ((c i : ℂ) * phase (g i) (log a))) := (h i).const_mul _
  have hb (n i : ℕ) : ‖f n i‖ ≤ |c i| := by
    simp only [f, norm_mul, phase_norm, mul_one, Complex.norm_real, norm_eq_abs, le_refl]
  have he := tendsto_tsum_of_dominated_convergence (f := f)
    (g := fun i => (c i : ℂ) * phase (g i) (log a)) hc hlim (Eventually.of_forall hb)
  exact (Complex.continuous_re.tendsto _).comp he

end MathLab.Sampling
