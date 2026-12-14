module

public import MathLab.RecoverSimultaneous

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W U : Reports K I} {V : Space K I} {r : I → ℤ} {y : K}
  {u v d : ℤ} {l : ℕ}

def slots (u : ℤ) (l : ℕ) := (range l).image fun (i : ℕ) => u + i

theorem card_slots (u : ℤ) (l : ℕ) : (slots u l).card = l := by
  unfold slots
  rw [card_image_of_injective,card_range]
  intro a b h
  exact Int.ofNat_inj.mp (add_left_cancel h)

theorem mem_slots : d ∈ slots u l ↔ u ≤ d ∧ d < u + l := by
  rw [slots,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have := mem_range.mp hi
    omega
  · rintro ⟨h₁,h₂⟩
    exact ⟨(d-u).toNat,mem_range.mpr (by omega),by omega⟩

/-- The longest constant interval measures exactly the available slack. -/
theorem width_iff (hl : 0 < l) :
    (∃ a b : ℤ, a + b + l ≤ s.card ∧ supported s W r y a V ∧
      supported s (tests W) (-r) y b (perp V)) ↔
    ∃ a, ∀ d ∈ slots a l, fiber s W r y d = V := by
  constructor
  · rintro ⟨a,b,he,hf,hg⟩
    refine ⟨a,fun d hd => ?_⟩
    have hh := mem_slots.mp hd
    exact plateau hf hg hh.1 (by omega)
  · rintro ⟨a,ha⟩
    have h₁ := ha a (mem_slots.mpr (by omega))
    have h₂ := ha (a+l-1) (mem_slots.mpr (by omega))
    refine ⟨a,(s.card:ℤ)-1-(a+l-1),by omega,supported_iff.mpr h₁.ge, supported_iff.mpr ?_⟩
    rw [dual,h₂]

theorem flat_rank {a b : ℤ} (ha : fiber s W r y a = V) (hb : fiber s W r y b = V)
    (hl : a ≤ d) (hr : d ≤ b) (z : K) :
    fiber s W r z d = fiber s W r z a := by
  have e : fiber s W r y d = V :=
    le_antisymm ((fiber_mono _ _ _ _ hr).trans_eq hb) (ha.ge.trans (fiber_mono _ _ _ _ hl))
  symm
  refine Submodule.eq_of_le_of_finrank_eq (fiber_mono s W r z hl) ?_
  rw [uniform_rank s z y W r a,uniform_rank s z y W r d,e,ha]

/-- Estimate the full curve at every point after a further change to the
reports. A certificate at just one point controls the entire curve. -/
theorem reserve (ha : supported s W r y u V)
    (hb : supported s (tests W) (-r) y v (perp V))
    (h : u + v + changes s W U < s.card) :
    ∃ d : ℤ, u ≤ d ∧ d + v < s.card ∧ ∀ z, fiber s U r z d = fiber s W r z u := by
  let l := ((s.card:ℤ)-u-v).toNat
  have hl : changes s W U < (slots u l).card := by
    rw [card_slots]
    unfold l
    omega
  have he : ∀ d ∈ slots u l, ∀ z, fiber s W r z d = fiber s W r z u := by
    intro a hh z
    obtain ⟨hu,hv⟩ := mem_slots.mp hh
    unfold l at hv
    exact flat_rank (plateau ha hb le_rfl (by omega)) (plateau ha hb hu (by omega)) hu le_rfl z
  obtain ⟨d,hd,e⟩ := preserves_curve (slots u l) he hl
  obtain ⟨h₁,h₂⟩ := mem_slots.mp hd
  unfold l at h₂
  exact ⟨d,h₁,by omega,e⟩

end MathLab.Recovery

