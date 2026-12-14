module

public import MathLab.InfoOneLetter

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

omit [Fintype A] [Fintype I] in
theorem Within.agree {R : I → Type} [∀ i, Fintype (R i)]
    {f : ∀ i, A → R i} {n : ℕ} {s : Finset (Fin n → A)} {b : I → ℝ}
    (hs : Within f b s) (i : I) (hb : n * b i < Real.log 2) {w y : Fin n → A}
    (hw : w ∈ s) (hy : y ∈ s) : many f n i w = many f n i y := by
  have he : (s.image (many f n i)).card ≤ 1 := by
    by_contra! ha
    have hl : Real.log 2 ≤ Real.log (s.image (many f n i)).card := Real.log_le_log
      (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast (show 2 ≤ (s.image (many f n i)).card from ha))
    exact (hl.trans (hs.2 i)).not_gt hb
  exact card_le_one.mp he _ (mem_image_of_mem _ hw) _ (mem_image_of_mem _ hy)

namespace Bits

/-- m different observers, each seeing one of the m bits. -/
def observe (m : ℕ) (i : Fin m) (x : Fin m → Bool) := x i

def add (x y : Bool) := Bool.xor x y

theorem bitLatin : Latin add := by
  constructor
  · intro x a b h
    cases x <;> cases a <;> cases b <;> simp_all [add]
  · intro x a b h
    cases x <;> cases a <;> cases b <;> simp_all [add]

def join (m : ℕ) (x y : Fin m → Bool) (i : Fin m) := add (x i) (y i)

theorem compatible (m : ℕ) : Compatible (observe m) (join m) (fun _ => add) := by
  refine ⟨⟨?_,?_⟩,fun _ => bitLatin,fun _ _ _ => rfl⟩
  · intro x a b h
    exact funext fun i => bitLatin.row (x i) (congrFun h i)
  · intro x a b h
    exact funext fun i => bitLatin.col (x i) (congrFun h i)

theorem forced {m n : ℕ} {b : ℝ} (hb : n * b < Real.log 2)
    {s : Finset (Fin n → Fin m → Bool)} (hs : Within (observe m) (fun _ => b) s) :
    s.card = 1 := by
  refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr hs.1)
  intro w hw y hy
  funext j i
  exact congrFun (hs.agree i hb hw hy) j

/-- With budget just below one bit per observer on the whole word, no
two distinct words fit. The fractional optimum loses an arbitrarily small
fraction of the full log alphabet relative to a single letter. -/
theorem sharp (m n : ℕ) (hn : 0 < n) (w : ℝ) (hw : 0 ≤ w) (hw' : w < 1) :
    ∃ b : ℝ, 0 ≤ b ∧
      (∀ s : Finset (Fin n → Fin m → Bool), Within (observe m) (fun _ => b) s → s.card = 1) ∧
      (∃ p : Law (Menu (observe m) (fun _ => false)),
        Menu.feasible (fun _ => b) p ∧
        w * Real.log (Fintype.card (Fin m → Bool)) ≤ n * p.avg Menu.rate) := by
  let a : Fin m → Bool := fun _ => false
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := w / (n : ℝ)
  have ht : 0 ≤ t := div_nonneg hw hN.le
  have ht' : t ≤ 1 := (div_le_one hN).mpr
    (hw'.le.trans (by exact_mod_cast (show 1 ≤ n from hn)))
  have he : (n : ℝ) * t = w := mul_div_cancel₀ _ hN.ne'
  refine ⟨t * Real.log 2, mul_nonneg ht h2.le,
    fun _ hs => forced (by rw [← mul_assoc, he]; exact mul_lt_of_lt_one_left h2 hw') hs, ?_⟩
  let l : Law (Fin m → Bool) := Law.uniform univ univ_nonempty
  obtain ⟨p,hp,hq⟩ := (compatible m).profile a l
  have hL : l.H = Real.log (Fintype.card (Fin m → Bool)) := Law.H_uniform _ _
  let u := Menu.one (observe m) a
  have hh := sub_nonneg.mpr ht'
  have hh' : 1-t ≤ 1 := sub_le_self _ ht
  refine ⟨p.toward u (1-t) hh hh', fun i => ?_, ?_⟩
  · rw [Law.avg_toward, sub_sub_cancel, Menu.cost_one, mul_zero, add_zero]
    refine mul_le_mul_of_nonneg_left ((hq i).trans ((Law.H_le_log _).trans ?_)) ht
    have hcard : ((l.map (observe m i)).supp.card : ℝ) ≤ 2 := by
      exact_mod_cast (card_le_univ (l.map (observe m i)).supp)
    exact Real.log_le_log (Law.cast_card_pos (Law.supp_nonempty _)) hcard
  · have hr : u.rate = 0 := by simp [u,Menu.rate,Menu.one,Menu.set]
    rw [Law.avg_toward, sub_sub_cancel, hr, mul_zero, add_zero, ← mul_assoc, he]
    exact mul_le_mul_of_nonneg_left (hL.symm.trans_le hp) hw

end Bits

end MathLab.FiniteInfo

