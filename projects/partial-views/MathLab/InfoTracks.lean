module

public import MathLab.InfoSlices
public import Mathlib.Data.Fintype.Fin

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Pairs

/-- Track lengths m, n, p count the possible strings in each track. The
budgets u, v, w put caps on the numbers of AB, AC, BC reports. -/
def Plan {m : ℕ} (n p u v : ℕ) (b c : Fin m → ℕ) : Prop :=
  Antitone b ∧ Antitone c ∧ (∀ i, b i ≤ n) ∧ (∀ i, c i ≤ p) ∧
  (∑ i, b i) ≤ u ∧ (∑ i, c i) ≤ v

def value {m : ℕ} (w : ℕ) (b c : Fin m → ℕ) := ∑ i, min w (b i * c i)

variable {m n p u v w : ℕ}

def profile (s : Finset (A × Fin m)) (i : Fin m) : Finset A :=
  univ.filter fun a => i.val < (fiber s a).card

theorem profile_anti (s : Finset (A × Fin m)) : Antitone (profile s) := by
  intro i j h a ha
  exact mem_filter.mpr ⟨mem_univ _, Nat.lt_of_le_of_lt h (mem_filter.mp ha).2⟩

theorem profile_card (s : Finset (A × Fin m)) :
    (∑ i, (profile s i).card) = s.card := by
  simp only [profile, card_filter]
  rw [sum_comm, split_card s]
  apply sum_congr rfl
  intro a _
  have h : (fiber s a).card ≤ m := by simpa using card_le_univ (fiber s a)
  rw [← card_filter, Fin.card_filter_val_lt, min_eq_right h]

omit [Fintype A] [Fintype B] in
theorem swap_card [DecidableEq (B × A)] (s : Finset (A × B)) : (s.image Prod.swap).card = s.card :=
  card_image_of_injective _ (fun x y h => by simpa using congrArg Prod.swap h)

def tracks (s : Finset (Fin m × Fin n × Fin p)) (u v w : ℕ) : Prop :=
  (view Prod.fst s).card ≤ u ∧ (view Prod.snd s).card ≤ v ∧ (s.image Prod.snd).card ≤ w

omit [Fintype B] [Fintype C] in
theorem profile_le [DecidableEq (B × Fin m)] [DecidableEq (C × Fin m)] (s : Finset (Fin m × B)) (f : B → C) (x : B) :
    fiber (s.image Prod.swap) x ⊆ fiber ((view f s).image Prod.swap) (f x) := by
  intro j hj
  obtain ⟨⟨a,b⟩,hs,h⟩ := mem_image.mp (mem_fiber.mp hj)
  change (b,a) = (x,j) at h
  cases h
  refine mem_fiber.mpr <| mem_image.mpr ⟨(j,f x),mem_fiber.mp ?_,rfl⟩
  rw [fiber_view]
  exact mem_image.mpr ⟨x,mem_fiber.mpr hs,rfl⟩

/-- Levels count BC pairs admitting more than i different A values.
They are contained in rectangles whose side lengths decrease together. -/
theorem plan_upper (s : Finset (Fin m × Fin n × Fin p)) (h : tracks s u v w) :
    ∃ b c : Fin m → ℕ, Plan n p u v b c ∧ s.card ≤ value w b c := by
  let h₁ := (view Prod.fst s).image Prod.swap
  let h₂ := (view Prod.snd s).image Prod.swap
  let h₃ := s.image Prod.swap
  let b := fun i => (profile h₁ i).card
  let c := fun i => (profile h₂ i).card
  refine ⟨b,c,⟨fun _ _ e => card_le_card (profile_anti h₁ e),
      fun _ _ e => card_le_card (profile_anti h₂ e),?_,?_,?_,?_⟩,?_⟩
  · intro i
    simpa [b] using card_le_univ (profile h₁ i)
  · intro i
    simpa [c] using card_le_univ (profile h₂ i)
  · exact (profile_card h₁).le.trans ((swap_card _).le.trans h.1)
  · exact (profile_card h₂).le.trans ((swap_card _).le.trans h.2.1)
  calc
    s.card = ∑ i, (profile h₃ i).card := (swap_card s).symm.trans (profile_card h₃).symm
    _ ≤ value w b c := by
      apply sum_le_sum
      intro i _
      have incl : profile h₃ i ⊆ s.image Prod.snd ∩ (profile h₁ i ×ˢ profile h₂ i) := by
        intro z hz
        have hz' := (mem_filter.mp hz).2
        obtain ⟨a,ha⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hz')
        have he := mem_fiber.mp ha
        have hmem : (a,z) ∈ s := by
          obtain ⟨q,hq,eq⟩ := mem_image.mp he
          have : q = (a,z) := by simpa using congrArg Prod.swap eq
          exact this ▸ hq
        refine mem_inter.mpr ⟨mem_image.mpr ⟨(a,z),hmem,rfl⟩, mem_product.mpr ⟨?_,?_⟩⟩
        · exact mem_filter.mpr ⟨mem_univ _, hz'.trans_le (card_le_card (profile_le s Prod.fst z))⟩
        · exact mem_filter.mpr ⟨mem_univ _, hz'.trans_le (card_le_card (profile_le s Prod.snd z))⟩
      exact (card_le_card incl).trans <| le_min
        ((card_le_card inter_subset_left).trans h.2.2)
        ((card_le_card inter_subset_right).trans_eq (card_product _ _))

end Pairs

end MathLab.FiniteInfo

