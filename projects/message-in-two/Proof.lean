module

public import Questions
public import MathLab.MessageSharp

@[expose] public section
noncomputable section
namespace Proof
open MathLab.LogCode MathLab.LogCode.Residue

variable {a b : ℕ → ℕ} {t : ℝ} {m B k : ℕ}

theorem names : Questions.Reads b t ↔ Names b t := by
  constructor
  · rintro ⟨x,hx,h,e⟩
    refine ⟨x,⟨hx,fun i => ?_⟩,e⟩
    rw [letter,max_eq_left (h (i+1)).1.le,← (h i).2,Real.log_exp]
  · rintro ⟨x,hx,e⟩
    exact ⟨x,hx.bound,fun i => ⟨hx.pos i,hx.exp i⟩,e⟩

theorem every : Questions.Every m t ↔ AllWords m t := by
  unfold Questions.Every AllWords
  simp_rw [names]
  rfl

theorem writes : Questions.Writes m B a b ↔ Admits m B a b := by
  unfold Questions.Writes Admits
  rw [names]
  rfl

theorem unlimited : Questions.Unlimited m B ↔ Unlimited m B := by
  unfold Questions.Unlimited Unlimited
  simp_rw [writes]

theorem delay : Questions.Delay m B k ↔ Delay m B k := by
  unfold Questions.Delay Delay
  simp_rw [writes]

theorem seedValue : Questions.SeedValue := by
  intro m a ha
  simp_rw [names]
  exact (bounded_iff a).mpr ⟨m,fun i => by exact_mod_cast (ha i).le⟩

theorem singleWord : Questions.SingleWord := by
  intro m a s t hm ha hs
  simp_rw [names]
  exact lift_iff hm ha (names.mp hs)

theorem atEquality : Questions.AtEquality := by
  intro m a b s ha hb hc
  exact at_edge (m:=m) (names.mp ha) (names.mp hb) hc

theorem above : Questions.Above := by
  intro m a s t hm ha hs ht
  simp_rw [names]
  exact many hm ha (names.mp hs) ht

theorem thresholdTest : Questions.Threshold := by
  intro m t hm ht
  exact every.trans (threshold hm ht)

theorem alphabet : Questions.Alphabet := by
  intro m hm
  exact every.trans (four hm)

theorem prices : Questions.Prices := by
  intro m B k hm
  exact delay.trans (sharp hm)

theorem allFuture : Questions.AllFuture := by
  intro m B hm
  exact unlimited.trans ((full hm).trans delay.symm)

theorem noMessage : Questions.NoMessage := by
  intro B
  constructor
  · rintro ⟨b,hb,hcap⟩
    have h : Unlimited 1 B := by
      intro a ha
      exact ⟨b,names.mp hb,by intro i; have := ha i; omega,hcap⟩
    exact absolute_lb (by decide) h
  · intro h
    obtain ⟨b,hb,_,hB⟩ := (cap5.unlimited.mono h) (fun _ => 0) (fun _ => by decide)
    exact ⟨b,names.mpr hb,hB⟩

#print axioms seedValue
#print axioms singleWord
#print axioms atEquality
#print axioms above
#print axioms thresholdTest
#print axioms alphabet
#print axioms prices
#print axioms allFuture
#print axioms noMessage

end Proof

