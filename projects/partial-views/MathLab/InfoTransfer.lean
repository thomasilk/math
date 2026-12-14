module

public import MathLab.InfoBase

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

/-!
Numerical consequences of *specified input inequalities* in the period
manuscript. This file does not construct thermal grids, shears or embeddings.
The variables below represent macroscopic limiting sizes.
-/

namespace Transfer

/-- One source, subbands indexed by B, rows indexed by I. Each receiving
packet is allowed its own full-band upper bound. All source tests must use
the same source sizes. Loss may cover a residual kernel or a transfer error. -/
theorem aggregate (source : ℝ) (part : B → ℝ) (seen recv : I → B → ℝ)
    (limit : I → ℝ) (loss : B → ℝ)
    (hparts : source = ∑ j, part j)
    (hkernel : ∀ j, part j ≤ (∑ i, seen i j) + loss j)
    (htransfer : ∀ i j, seen i j = recv i j)
    (hcollect : ∀ i, ∑ j, recv i j ≤ limit i) :
    source ≤ (∑ i, limit i) + ∑ j, loss j := by
  rw [hparts]
  have h := sum_le_sum (s := univ) fun j _ => hkernel j
  simp only [htransfer, sum_add_distrib] at h
  rw [sum_comm] at h
  exact h.trans (add_le_add (sum_le_sum (fun i _ => hcollect i)) le_rfl)

/-- Size formula on the full source band with dormant Hodge flag. -/
def initial (R q h w t : ℝ) := 2*R*q + t*(2*h-w)

/-- Target wire with weight m, active index s and dormant index p. -/
def wire (R m s p t : ℝ) := 2*R-m + 2*t*s + 2*(1-t)*p

/-- A comparison that includes this single auxiliary wire in the same
finite list forces agreement of the selected length parameters. -/
theorem calibrate {R u v : ℝ} (h : wire R 0 1 0 u = wire R 0 1 0 v) : u = v := by
  unfold wire at h
  linarith

/-- Numerical end of the paper's mean order estimate. Requires only a common
positive lower bound, allowing every receiving grid its own length. -/
theorem mean {R q h w a t t₀ : ℝ} (v : I → ℝ)
    (nq : (Fintype.card I : ℝ) = q) (hq : 0 < q) (ha : 0 ≤ a)
    (ht : 0 < t₀) (hu : t₀ ≤ t) (ht1 : t₀ ≤ 1) (hv : ∀ i, t₀ ≤ v i)
    (hw : w ≤ a*q)
    (hsize : initial R q h w t ≤ ∑ i, wire R (-a) 0 a (v i)) :
    h / q ≤ (3 - t₀) / (2*t₀) * a := by
  have he : initial R q h w t ≤ (2*R + (3-2*t₀)*a)*q := by
    refine hsize.trans ?_
    calc _ ≤ ∑ _i : I, (2*R + (3-2*t₀)*a) := by
            refine sum_le_sum fun i _ => ?_
            unfold wire
            linarith only [mul_le_mul_of_nonneg_right (hv i) ha]
         _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, nq, mul_comm]
  have hb : t₀ * (2*h-w) ≤ (3-2*t₀)*a*q := by
    rcases le_total (2*h-w) 0 with h₁|h₁
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le h₁).trans
        (mul_nonneg (mul_nonneg (by linarith) ha) hq.le)
    · have hh := mul_le_mul_of_nonneg_right hu h₁
      unfold initial at he
      linarith only [hh, he]
  rw [div_le_iff₀ hq, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hb, mul_le_mul_of_nonneg_left hw ht.le]

/-- After calibration, the exact algebra with different row targets and
an additive loss. The weight sums are total weights. -/
theorem calibrated {R q h w t L : ℝ} (v s p m : I → ℝ)
    (nq : (Fintype.card I : ℝ) = q) (ht : 0 < t)
    (cal : ∀ i, wire R 0 1 0 (v i) = wire R 0 1 0 t)
    (hsize : initial R q h w t ≤ (∑ i, wire R (m i) (s i) (p i) (v i)) + L) :
    h - w/2 ≤ (∑ i, (s i - m i/2)) + (t⁻¹-1)*(∑ i, (p i - m i/2)) + L/(2*t) := by
  have he (i : I) : wire R (m i) (s i) (p i) (v i) =
      2*R + 2*t*(s i-m i/2) + 2*(1-t)*(p i-m i/2) := by
    rw [calibrate (cal i), wire]
    ring
  simp only [initial, he, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    card_univ, nq] at hsize
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_add, ← mul_assoc (2*t) (t⁻¹-1)]
  have hcancel : 2*t*(t⁻¹-1) = 2*(1-t) := by field_simp
  rw [hcancel]
  linarith only [hsize]


/-- A pure source of weight w. In particular the extra term uses the Hodge
half-width P - w/2, unchanged by a simultaneous Tate shift of the data. -/
theorem pure {R q h w t t₀ P L : ℝ} (v s : I → ℝ)
    (nq : (Fintype.card I : ℝ) = q) (hq : 0 < q)
    (h0 : 0 < t₀) (ht : t₀ ≤ t) (hP : w/2 ≤ P) (hL : 0 ≤ L)
    (cal : ∀ i, wire R 0 1 0 (v i) = wire R 0 1 0 t)
    (hsize : initial R q h (w*q) t ≤ (∑ i, wire R w (s i) P (v i)) + L) :
    h / q ≤ (∑ i, s i) / q + (t₀⁻¹-1)*(P-w/2) + L/(2*t₀*q) := by
  have h1 := calibrated v s (fun _ => P) (fun _ => w) nq (h0.trans_le ht) cal hsize
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, nq] at h1
  have h2 : (t⁻¹-1)*(P-w/2)*q ≤ (t₀⁻¹-1)*(P-w/2)*q := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr hP)) hq.le
    exact sub_le_sub (by simpa only [one_div] using one_div_le_one_div_of_le h0 ht) le_rfl
  have h3 : L/(2*t) ≤ L/(2*t₀) :=
    div_le_div_of_nonneg_left hL (by positivity) (mul_le_mul_of_nonneg_left ht (by norm_num))
  rw [div_le_iff₀ hq, add_mul, add_mul, div_mul_cancel₀ _ hq.ne', ← div_div, div_mul_cancel₀ _ hq.ne']
  linarith only [h1,h2,h3]

/-- If all positive integer stretches are permitted with the same bounded
overhead, the overhead vanishes from the limiting inequality. -/
theorem stretch {h s C : ℝ} (hs : ∀ n : ℕ, 0 < n → (n:ℝ)*h ≤ n*s + C) :
    h ≤ s := by
  by_contra! hn
  obtain ⟨a,ha⟩ := exists_nat_gt (C/(h-s))
  have hv := (div_lt_iff₀ (sub_pos.mpr hn)).mp ha
  have hm := mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ ↑(a+1) by push_cast; linarith)
    (sub_nonneg.mpr hn.le)
  have hh := hs (a+1) (Nat.succ_pos _)
  linarith only [hv,hm,hh]

end Transfer

end MathLab.FiniteInfo

