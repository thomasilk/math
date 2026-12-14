import MathLab.SampleBound

/-!
A one-sided pole criterion plus an explicit formula implies a sparse
criterion. The continuous pole criterion is an explicit hypothesis here.
No assertion about a particular L-function is used in this abstract result.
-/
noncomputable section
namespace MathLab.Sampling
open Real Filter

variable {p c : ℕ → ℂ} {β η K : ℝ} {S : Set ℝ} {R : ℝ → ℝ}

theorem upper_of_re (hs : Summable fun i => ‖c i‖) (hr : Approx R p c)
    (hβ : 1 / 2 ≤ β) (hp : ∀ i, (p i).re ≤ β) : Upper R β := by
  obtain ⟨E, hE, hEs⟩ := hr
  have hc : 0 ≤ ∑' i, ‖c i‖ := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨E + (∑' i, ‖c i‖), add_nonneg hE hc, ?_⟩
  filter_upwards [hEs, eventually_ge_atTop (1 : ℝ)] with x he hx
  have h₁ := (le_abs_self _).trans ((abs_signal hs hp hx))
  have h₂ := (abs_le.mp he).2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hx (sub_le_sub hβ (le_refl 1))) hE)
  rw [add_mul]
  linarith only [h₁, h₂]

/-- Raising the sampled exponent arbitrarily little suffices. The supremum
argument does not require the existence of a rightmost frequency. -/
theorem sparse_iff (hs : Summable fun i => ‖c i‖)
    (hh : Summable fun i => ‖c i‖ * √‖p i - 1‖) (hr : Approx R p c)
    (hp : ∀ i, (p i).re ≤ 1) (hη : 0 < η) (hK : 0 ≤ K) (hS : Covers S η K)
    (hβ : 1 / 2 ≤ β) (hβ' : β ≤ 1)
    (hdetect : ∀ b : ℝ, β < b → b < 1 → Upper R b → ∀ i, (p i).re ≤ b) :
    UpperOn R S β ↔ ∀ i, (p i).re ≤ β := by
  constructor
  · intro hsample
    let V := Set.range fun i => (p i).re
    have hb : ∀ t ∈ V, t ≤ 1 := by rintro _ ⟨i, rfl⟩; exact hp i
    have hn : V.Nonempty := ⟨_, 0, rfl⟩
    let B := sSup V
    have hB : B ≤ 1 := csSup_le hn hb
    have hall (i : ℕ) : (p i).re ≤ B := le_csSup (show BddAbove V from ⟨1, hb⟩) ⟨i, rfl⟩
    suffices h : B ≤ β from fun i => (hall i).trans h
    by_contra! h
    let b := max ((β + B) / 2) (B - η / 2)
    have hbl : β < b := lt_max_of_lt_left (by linarith)
    have hbu : b < B := max_lt (by linarith) (by linarith)
    have hout := transfer hs hh hr hall hB hK hS hβ hβ' hsample hbl.le (le_max_right _ _)
    have himp := hdetect b hbl (hbu.trans_le hB) hout
    exact hbu.not_ge (csSup_le hn (by rintro _ ⟨i, rfl⟩; exact himp i))
  · intro hre
    obtain ⟨A, hA, h⟩ := upper_of_re hs hr hβ hre
    exact ⟨A, hA, h.mono fun _ hx _ => hx⟩

theorem powers_iff (hs : Summable fun i => ‖c i‖)
    (hh : Summable fun i => ‖c i‖ * √‖p i - 1‖) (hr : Approx R p c)
    (hp : ∀ i, (p i).re ≤ 1) (hβ : 1 / 2 ≤ β) (hβ' : β ≤ 1)
    (hdetect : ∀ b : ℝ, β < b → b < 1 → Upper R b → ∀ i, (p i).re ≤ b)
    {d : ℕ} (hd : 0 < d) :
    (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, R ((n : ℝ) ^ d) ≤ A * ((n : ℝ) ^ d) ^ (β - 1)) ↔
      ∀ i, (p i).re ≤ β := by
  rw [← powers_upper_iff hd]
  exact sparse_iff hs hh hr hp (by positivity) (by positivity) (powers_cover hd) hβ hβ' hdetect

end MathLab.Sampling
