module

public import MathLab.MessageOne

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


variable {B n k : ℕ}

/-- Largest written digit one must allow. Values for m beyond 4 are
irrelevant because a fifth message symbol already fails with no cap. -/
def price (m k : ℕ) : ℕ :=
  if m = 1 then 5 else if m = 2 then 29 else
  if m = 3 then (if k = 0 then 111 else 110)
  else (if k = 0 then 374 else 371)

theorem Unlimited.small (h : Unlimited m B) (hm : 0 < m) : m ≤ 4 := by
  apply (four hm).mp
  intro a ha
  obtain ⟨b,hb,hc,_⟩ := h a ha
  exact ⟨_,hb,hc⟩

theorem absolute_lb (hm : 0 < m) (h : Unlimited m B) : price m 1 ≤ B := by
  have hu := h.small hm
  interval_cases m
  · by_contra! hn
    exact exclude4 (h.mono (Nat.lt_succ_iff.mp hn))
  · by_contra! hn
    exact exclude28 (h.mono (Nat.lt_succ_iff.mp hn))
  · by_contra! hn
    exact exclude109 (h.mono (Nat.lt_succ_iff.mp hn))
  · by_contra! hn
    exact exclude370 (h.mono (Nat.lt_succ_iff.mp hn))

theorem produce (hm : 0 < m) (hu : m ≤ 4) (k : ℕ) : Delay m (price m k) k := by
  interval_cases m
  · exact cap5.mono le_rfl (Nat.zero_le _)
  · exact cap29.mono le_rfl (Nat.zero_le _)
  · cases k
    · exact cap111
    · exact cap110.mono le_rfl (by omega)
  · cases k
    · exact cap374
    · exact cap371.mono le_rfl (by omega)

/-- Exact answer for every finite delay, including zero. -/
theorem sharp (hm : 0 < m) : Delay m B k ↔ m ≤ 4 ∧ price m k ≤ B := by
  constructor
  · intro h
    have hu := h.unlimited.small hm
    refine ⟨hu,?_⟩
    have hl := absolute_lb hm h.unlimited
    by_cases hk : k = 0
    · subst k
      interval_cases m
      · exact hl
      · exact hl
      · by_contra! hn
        exact exclude110 (h.mono (Nat.lt_succ_iff.mp hn) le_rfl)
      · by_contra! hn
        exact exclude373 (h.mono (Nat.lt_succ_iff.mp hn) le_rfl)
    · simpa [price,hk] using hl
  · rintro ⟨hu,hc⟩
    exact (produce hm hu k).mono hc le_rfl

/-- Having access to the whole future never improves on one symbol. -/
theorem full (hm : 0 < m) : Unlimited m B ↔ Delay m B 1 := by
  exact ⟨fun h => (sharp hm).mpr ⟨h.small hm,absolute_lb hm h⟩,Delay.unlimited⟩

end MathLab.LogCode.Residue

