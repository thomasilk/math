module

public import MathLab.InfoPricesDual
public import MathLab.InfoWord
public import MathLab.InfoBlocks

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

/-- Menus need only one representative block through a fixed reference letter
per price vector, plus the one-letter code. -/
def Menu (f : ∀ i, A → R i) (x : A) :=
  {s : Finset A // s = {x} ∨ ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ s = block f c x}

namespace Menu

variable {f : ∀ i, A → R i} {x : A}

instance : Fintype (Menu f x) := by unfold Menu; infer_instance

def one (f : ∀ i, A → R i) (x : A) : Menu f x := ⟨{x}, Or.inl rfl⟩

def pick (f : ∀ i, A → R i) (x : A) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) :
    Menu f x := ⟨block f c x, Or.inr ⟨c,hc,rfl⟩⟩

def set (a : Menu f x) : Finset A := a.val

def rate (a : Menu f x) : ℝ := Real.log a.set.card

def cost (i : I) (a : Menu f x) : ℝ := Real.log (a.set.image (f i)).card

@[simp] theorem cost_one (f : ∀ i, A → R i) (x : A) (i : I) : cost i (one f x) = 0 := by
  simp [one, cost, set]

theorem score_pick (f : ∀ i, A → R i) (x : A) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) :
    rate (pick f x c hc) - ∑ i, c i * cost i (pick f x c hc) =
      countScore f c (block f c x) := rfl

def feasible (b : I → ℝ) (p : Law (Menu f x)) : Prop := ∀ i, p.avg (cost i) ≤ b i

theorem one_ok (f : ∀ i, A → R i) (x : A) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) :
    feasible b (Law.pure (one f x)) := by
  intro i
  simpa [Law.avg, Law.pure, ite_mul] using hb i

theorem maximizing (f : ∀ i, A → R i) (x : A) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) :
    ∃ p : Law (Menu f x), feasible b p ∧ ∀ q : Law (Menu f x), feasible b q → q.avg rate ≤ p.avg rate := by
  have ht : IsClosed {p : Law (Menu f x) | feasible b p} := by
    rw [show {p : Law (Menu f x) | feasible b p} =
        ⋂ i, {p : Law (Menu f x) | p.avg (cost i) ≤ b i} from by
          ext; simp [feasible]]
    exact isClosed_iInter fun i => isClosed_le (Law.continuous_avg _) continuous_const
  have h := Law.simplex.of_isClosed_subset ht (Set.subset_univ _)
  obtain ⟨p,hp,he⟩ := h.exists_isMaxOn ⟨_, one_ok f x hb⟩ (Law.continuous_avg rate).continuousOn
  exact ⟨p,hp,fun _ hq => he hq⟩

end Menu

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}

theorem Compatible.menu_ne (k : Compatible f op v) {x : A} (a : Menu f x) :
    x ∈ a.set := by
  rcases a with ⟨a,ha⟩
  change x ∈ a
  rcases ha with rfl | ⟨c, _, rfl⟩
  · exact mem_singleton_self _
  · exact k.self _ _

/-- Every code, despite dependencies between its coordinates, is dominated
by one mixture of blocks for reward and *all* budgets simultaneously. -/
theorem Compatible.dominate (k : Compatible f op v) (x : A) {n : ℕ} (hn : 0 < n)
    {s : Finset (Fin n → A)} (hs : s.Nonempty) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hcost : ∀ i, Real.log (s.image (many f n i)).card ≤ n * b i) :
    ∃ p : Law (Menu f x), Real.log s.card ≤ n * p.avg Menu.rate ∧ Menu.feasible b p := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) :
      ∃ a : Menu f x, Real.log s.card / n - ∑ i, c i * b i ≤
        a.rate - ∑ i, c i * Menu.cost i a := by
    refine ⟨Menu.pick f x c hc, ?_⟩
    rw [Menu.score_pick, sub_le_iff_le_add, div_le_iff₀' hn']
    exact word_budget f c hc (k.block_best hc x) hs b hcost
  obtain ⟨p,hr,hp⟩ := Minimax.afford Menu.rate Menu.cost _ b
    ⟨Menu.one f x, fun i => by rw [Menu.cost_one]; exact hb i⟩ ha
  exact ⟨p,(div_le_iff₀' hn').mp hr,hp⟩

/-- Equivalent description by all nonnegative price vectors. -/
theorem Compatible.rate_iff (k : Compatible f op v) (x : A) (z : ℝ)
    {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) :
    (∃ p : Law (Menu f x), z ≤ p.avg Menu.rate ∧ Menu.feasible b p) ↔
    ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → z ≤ countScore f c (block f c x) + ∑ i, c i * b i := by
  constructor
  · rintro ⟨p,hz,hp⟩ c hc
    apply hz.trans
    refine Minimax.price_upper Menu.rate Menu.cost _ b p hp c hc (fun a => ?_)
    exact (count_le f c hc (show a.set.Nonempty from ⟨x,k.menu_ne a⟩)).trans
      (k.block_best hc _ _)
  · intro h
    refine Minimax.afford Menu.rate Menu.cost _ b
      ⟨Menu.one f x, fun i => by rw [Menu.cost_one]; exact hb i⟩ (fun c hc => ?_)
    exact ⟨Menu.pick f x c hc, sub_le_iff_le_add.mpr (h c hc)⟩

end MathLab.FiniteInfo

