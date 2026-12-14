module

public import MathLab.InfoScore
public import MathLab.InfoGibbs

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

variable (f : ∀ i, A → R i) (c : I → ℝ) (q : ∀ i, Law (R i))

/-- A normalized finite Brascamp–Lieb product. A zero price gives factor one. -/
def factor (x : A) : ℝ := ∏ i, q i (f i x) ^ c i

omit [Fintype A] in
theorem factor_nonneg (x : A) : 0 ≤ factor f c q x :=
  prod_nonneg fun i _ => Real.rpow_nonneg ((q i).nonneg _) _

omit [Fintype A] in
theorem factor_pos {x : A} (h : 0 < factor f c q x) (i : I) (hi : c i ≠ 0) :
    0 < q i (f i x) := by
  refine ((q i).nonneg _).lt_of_ne ?_
  intro he
  apply h.ne'
  apply prod_eq_zero (mem_univ i)
  rw [← he, Real.zero_rpow hi]

omit [Fintype A] in
theorem factor_log {x : A} (h : 0 < factor f c q x) :
    Real.log (factor f c q x) = ∑ i, c i * Real.log (q i (f i x)) := by
  have hn : ∀ i ∈ univ, (q i (f i x)) ^ c i ≠ 0 := prod_ne_zero_iff.mp h.ne'
  rw [factor, Real.log_prod hn]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : c i = 0
  · simp [hi]
  · exact Real.log_rpow (factor_pos f c q h i hi) _

theorem weighted_log (p : Law A) (hs : ∀ a, 0 < p a → 0 < factor f c q a) :
    (∑ a, p a * Real.log (factor f c q a)) = -∑ i, c i * (p.map (f i)).cross (q i) := by
  calc ∑ a, p a * Real.log (factor f c q a) =
        ∑ a, p a * ∑ i, c i * Real.log (q i (f i a)) := by
          refine sum_congr rfl fun a _ => ?_
          rcases (p.nonneg a).eq_or_lt with h | h
          · simp [← h]
          · rw [factor_log f c q (hs a h)]
       _ = -∑ i, c i * (p.map (f i)).cross (q i) := by
          simp only [Law.cross, mul_neg, sum_neg_distrib, neg_neg, Law.push, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

theorem factor_bound (hc : ∀ i, 0 ≤ c i) (p : Law A)
    (hs : ∀ a, 0 < p a → 0 < factor f c q a) :
    p.H + ∑ a, p a * Real.log (factor f c q a) ≤ score f c p := by
  rw [weighted_log f c q p hs, ← sub_eq_add_neg, score]
  apply sub_le_sub_left
  refine sum_le_sum fun i _ => ?_
  by_cases hi : c i = 0
  · simp [hi]
  refine mul_le_mul_of_nonneg_left (Law.H_le_cross _ _ ?_) (hc i)
  intro y hy
  obtain ⟨x, rfl, hx⟩ := (p.map_pos _ _).mp hy
  exact factor_pos f c q (hs x hx) i hi

theorem bl_of_entropy (hc : ∀ i, 0 ≤ c i) (z : ℝ)
    (h : ∀ p, score f c p ≤ z) :
    ∑ x, factor f c q x ≤ Real.exp z := by
  rcases (sum_nonneg (s := univ) fun a _ => factor_nonneg f c q a).eq_or_lt with ht | ht
  · exact ht.symm.trans_le (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp ht,
      ← Law.gibbs_eq (factor f c q) (factor_nonneg f c q) ht]
  exact (factor_bound f c q hc _ (fun a => (Law.pos_norm _ _ ht a).mp)).trans (h _)

theorem bl_lower (p : Law A) :
    Real.exp (score f c p) ≤ ∑ x, factor f c (fun i => p.map (f i)) x := by
  let r := fun i => p.map (f i)
  have hs (a : A) (ha : 0 < p a) : 0 < factor f c r a :=
    prod_pos fun i _ => Real.rpow_pos_of_pos (ha.trans_le (p.mass_le (f i) a)) _
  have h := p.gibbs_upper _ (factor_nonneg f c r) hs
  rw [weighted_log _ _ _ _ hs] at h
  simp only [r, Law.cross_self, ← sub_eq_add_neg] at h
  have he := Real.exp_le_exp.mpr h
  rwa [Real.exp_log (p.pos_total _ (factor_nonneg f c r) hs)] at he

/-- Finite entropy duality, with arbitrary nonnegative real prices. -/
theorem entropy_iff_bl (hc : ∀ i, 0 ≤ c i) (z : ℝ) :
    (∀ p, score f c p ≤ z) ↔
    (∀ r : ∀ i, Law (R i), ∑ x, factor f c r x ≤ Real.exp z) := by
  constructor
  · exact fun h r => bl_of_entropy f c r hc z h
  · exact fun h p => Real.exp_le_exp.mp ((bl_lower f c p).trans (h _))

end MathLab.FiniteInfo

