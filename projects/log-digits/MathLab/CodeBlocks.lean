module

public import MathLab.CodeBounded
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function
variable {b : ℕ → ℕ}

/-- A block of m digits starting at n. The codomain remembers the actual
alphabet of b, which makes finiteness available without choosing a cutoff. -/
def view (b : ℕ → ℕ) (m n : ℕ) (i : Fin m) : Set.range b :=
  ⟨b (n+i.val),Set.mem_range_self _⟩

theorem finite_memory (hb : (Set.range b).Finite) (m N : ℕ)
    (det : ∀ i j, N ≤ i → N ≤ j → view b m i = view b m j → b (i+m) = b (j+m)) : Repeats b := by
  let _ := hb.to_subtype
  obtain ⟨u,v,huv,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => view b m (N+i))
  suffices hh : ∀ i j, N ≤ i → i < j → view b m i = view b m j → Repeats b by
    rcases huv.lt_or_gt with h|h
    · exact hh (N+u) (N+v) (by omega) (by omega) he
    · exact hh (N+v) (N+u) (by omega) (by omega) he.symm
  intro i j hi hij hs
  have eq (n : ℕ) : b (i+n) = b (j+n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < m
      · exact congrArg Subtype.val (congrFun hs ⟨n,hn⟩)
      · rw [show i+n=i+(n-m)+m by omega,show j+n=j+(n-m)+m by omega]
        apply det _ _ (by omega) (by omega)
        funext k
        apply Subtype.ext
        change b (i+(n-m)+k.val) = b (j+(n-m)+k.val)
        rw [Nat.add_assoc,Nat.add_assoc]
        exact ih (n-m+k.val) (by omega)
  refine ⟨i,j-i,by omega,fun n hn => ?_⟩
  have hh := eq (n-i)
  rwa [show i+(n-i)=n by omega,show j+(n-i)=n+(j-i) by omega,eq_comm] at hh

theorem different_next (hb : (Set.range b).Finite) (hn : ¬ Repeats b) (m N : ℕ) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ view b m i = view b m j ∧ b (i+m) ≠ b (j+m) := by
  by_contra! h
  exact hn (finite_memory hb m N h)

theorem alphabet {t : ℝ} (h : Names b t) : (Set.range b).Finite := by
  obtain ⟨x,hx,_⟩ := h
  obtain ⟨C,hC⟩ := hx.bound
  refine (Set.finite_Iic ⌈Real.exp C⌉₊).subset ?_
  rintro _ ⟨n,rfl⟩
  change b n ≤ ⌈Real.exp C⌉₊
  have h1 : (b n : ℝ) ≤ Real.exp C := by
    linarith [hx.pos (n+1),hx.exp n,Real.exp_le_exp.mpr (hC n)]
  exact_mod_cast h1.trans (Nat.le_ceil _)

end MathLab.LogCode

