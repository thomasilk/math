module

public import MathLab.InfoMenu
public import MathLab.InfoRound

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

/-- A deterministic code constrained by the number of reports each
observer could see on the whole word. Budgets are in nats per coordinate. -/
def Within (f : ∀ i, A → R i) (b : I → ℝ) {n : ℕ} (s : Finset (Fin n → A)) : Prop :=
  s.Nonempty ∧ ∀ i, Real.log (s.image (many f n i)).card ≤ n * b i

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}
    {x : A} {b : I → ℝ}

omit [Fintype A] in
theorem log_nneg {s : Finset A} (h : s.Nonempty) : 0 ≤ Real.log s.card :=
  Real.log_nonneg (by exact_mod_cast card_pos.mpr h)

theorem Compatible.rate_nonneg (k : Compatible f op v) (a : Menu f x) : 0 ≤ a.rate :=
  log_nneg (show a.set.Nonempty from ⟨x,k.menu_ne a⟩)

theorem Compatible.cost_nonneg (k : Compatible f op v) (i : I) (a : Menu f x) :
    0 ≤ Menu.cost i a :=
  log_nneg ((show a.set.Nonempty from ⟨x,k.menu_ne a⟩).image (f i))

def Menu.overhead (f : ∀ i, A → R i) (x : A) : ℝ := ∑ a : Menu f x, a.rate

/-- One product code conserves every budget exactly as an inequality.
Total rounding loss is bounded independently of the block length. -/
theorem Compatible.realize (k : Compatible f op v) (p : Law (Menu f x))
    (hp : Menu.feasible b p) (n : ℕ) :
    ∃ s : Finset (Fin n → A), Within f b s ∧
      n * p.avg Menu.rate - Menu.overhead f x ≤ Real.log s.card := by
  obtain ⟨u,hu⟩ := p.allocate n (Menu.one f x)
  let r := fun j => (u j).set
  have hs (j : Fin n) : (r j).Nonempty := ⟨x, k.menu_ne (u j)⟩
  refine ⟨Fintype.piFinset r, ⟨⟨fun _ => x,Fintype.mem_piFinset.mpr (fun j =>
    k.menu_ne (u j))⟩, fun i => ?_⟩, ?_⟩
  · rw [log_reports f r hs i]
    change (∑ j, Menu.cost i (u j)) ≤ _
    rw [hu _ (Menu.cost_one f x i)]
    exact (p.copies_cost n _ (k.cost_nonneg i)).trans
      (mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg n))
  · rw [log_product r hs]
    change _ ≤ ∑ j, Menu.rate (u j)
    rw [hu _ (by simp [Menu.rate,Menu.one,Menu.set])]
    exact p.copies_rate n _ k.rate_nonneg

/-- Exact asymptotic answer with finite-length upper and lower bounds.
The same probability vector is used for all observers and all lengths. -/
theorem Compatible.capacity (k : Compatible f op v) (x : A) (hb : ∀ i, 0 ≤ b i) :
    ∃ p : Law (Menu f x), Menu.feasible b p ∧
      (∀ q : Law (Menu f x), Menu.feasible b q → q.avg Menu.rate ≤ p.avg Menu.rate) ∧
      (∀ n : ℕ, 0 < n → ∀ s : Finset (Fin n → A), Within f b s →
        Real.log s.card ≤ n * p.avg Menu.rate) ∧
      (∀ n : ℕ, ∃ s : Finset (Fin n → A), Within f b s ∧
        n * p.avg Menu.rate - Menu.overhead f x ≤ Real.log s.card) := by
  obtain ⟨p,hp,hmax⟩ := Menu.maximizing f x hb
  refine ⟨p,hp,hmax,?_,k.realize p hp⟩
  intro n hn s hs
  obtain ⟨q,hq,e⟩ := k.dominate x hn hs.1 hb hs.2
  exact hq.trans (mul_le_mul_of_nonneg_left (hmax q e) (Nat.cast_nonneg n))

end MathLab.FiniteInfo

