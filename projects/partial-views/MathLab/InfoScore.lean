module

public import MathLab.InfoSquare
public import MathLab.InfoCompact

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

/-- Uncertainty of the input minus the total price of its observations. -/
def score (f : ∀ i, A → R i) (c : I → ℝ) (p : Law A) : ℝ :=
  p.H - ∑ i, c i * (p.map (f i)).H

/-- Cardinal analogue of the score. Used only on nonempty sets. -/
def countScore (f : ∀ i, A → R i) (c : I → ℝ) (s : Finset A) : ℝ :=
  Real.log s.card - ∑ i, c i * Real.log (s.image (f i)).card

variable (f : ∀ i, A → R i) (c : I → ℝ)

theorem continuous_score : Continuous (score f c) :=
  Law.continuous_H.sub (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Law.continuous_H_map (f i)))

theorem count_le (hc : ∀ i, 0 ≤ c i) {s : Finset A} (hs : s.Nonempty) :
    countScore f c s ≤ score f c (Law.uniform s hs) := by
  rw [countScore, score, Law.H_uniform]
  apply sub_le_sub_left
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (by simpa using ((Law.uniform s hs).map (f i)).H_le_log) (hc i)

structure Compatible (op : A → A → A) (v : ∀ i, R i → R i → R i) : Prop where
  letters : Latin op
  symbols : ∀ i, Latin (v i)
  hom : ∀ i a b, f i (op a b) = v i (f i a) (f i b)

variable {f} {op : A → A → A} {v : ∀ i, R i → R i → R i}

theorem Compatible.count_eq (k : Compatible f op v) {s : Finset A} (hs : Square op s) :
    score f c (Law.uniform s hs.ne) = countScore f c s := by
  rw [countScore, score, Law.H_uniform]
  congr 1
  exact sum_congr rfl fun i _ =>
    congrArg (c i * ·) (hs.uniform_map k.letters (f i) (k.symbols i) (k.hom i))

/-- A weighted average of conditional scores. The observation on each fiber
may use the value of the conditioning variable. -/
def after (p : Law A) (w : A → B) (g : A → C) (r : ∀ i, A → R i) : ℝ :=
  p.cond g w - ∑ i, c i * p.cond (r i) w

theorem after_eq (p : Law A) (w : A → B) (g : A → C) (r : ∀ i, A → R i) :
    after c p w g r = ∑ b, (p.map w b) *
      (((p.given w b).map g).H - ∑ i, c i * ((p.given w b).map (r i)).H) := by
  simp only [after, Law.cond, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem after_simple (p : Law A) (w : A → B) (g : A → C) (r : ∀ i, C → R i) :
    after c p w g (fun i => r i ∘ g) =
      ∑ b, p.map w b * score r c ((p.given w b).map g) := by
  simp only [after_eq, score, Law.map_map]

theorem average_bound (p : Law A) (t : A → ℝ) (m : ℝ) (ht : ∀ a, t a ≤ m) :
    ∑ a, p a * t a ≤ m := by
  calc ∑ a, p a * t a ≤ ∑ a, p a * m :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ht a) (p.nonneg a)
       _ = m := by rw [← sum_mul, Law.sum_mass, one_mul]

/-- Chain inequality with different output alphabets on the two layers. -/
theorem split_score {T : I → Type} [∀ i, Fintype (T i)]
    (hc : ∀ i, 0 ≤ c i) (p : Law A) (w : A → B) (g : A → C)
    (u : ∀ i, B → T i) (r : ∀ i, A → R i) :
    (p.map (fun x => (w x, g x))).H -
      ∑ i, c i * (p.map (fun x => (u i (w x), r i x))).H ≤
    score u c (p.map w) + after c p w g r := by
  rw [Law.chain, score, after, sub_add_sub_comm, ← sum_add_distrib]
  apply sub_le_sub_left
  refine sum_le_sum fun i _ => ?_
  rw [Law.map_map, ← mul_add]
  change _ ≤ c i * (p.map (fun x => ((u i ∘ w) x, r i x))).H
  rw [Law.chain]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (p.cond_le_coarse _ _ _)) (hc i)

end MathLab.FiniteInfo

