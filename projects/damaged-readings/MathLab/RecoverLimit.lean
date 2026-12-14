module

public import MathLab.RecoverMotion

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

namespace Motion

variable (A : Motion K I)

def parts (r : I → ℤ) (d : ℤ) := A.joint ∅ ⊥ r d

def probe (r : I → ℤ) (d : ℤ) (y : K) := A.read ∅ ⊥ r y d

def rank : ℕ := finrank K (A.plane 0)

variable {r : I → ℤ} {y z : K} {d e : ℤ} {f : Curve K I}

omit [Fintype I] in
theorem mem_parts : f ∈ A.parts r d ↔ (∀ i, within (f i) (d+r i)) ∧ f ∈ A.vectors := by
  simp [parts,joint, mem_fits]

omit [Fintype I] in
theorem larger (h : d ≤ e) : A.probe r d y ≤ A.probe r e y :=
  Submodule.map_mono (A.shrink (Subset.refl _) h)

omit [Fintype I] in
theorem probe_le : A.probe r d y ≤ A.plane y := A.read_le

theorem lift (r : I → ℤ) (x : I → K) (hx : x ∈ A.plane y) :
    ∃ d, x ∈ A.probe r d y := by
  obtain ⟨f,hf,rfl⟩ := hx
  let c (i : I) := ((f i).natDegree : ℤ) - r i
  let d := max 0 (univ.sup (fun i => (c i).toNat) : ℕ)
  refine ⟨d,f,(A.mem_parts.mpr ⟨?_,hf⟩),rfl⟩
  intro i
  have h := le_sup (f := fun i => (c i).toNat) (mem_univ i)
  unfold d c at *
  right
  omega

theorem growth (r : I → ℤ) (d : ℤ) (y : K) :
    finrank K (A.probe r d y) + finrank K (A.parts r (d-1)) =
      finrank K (A.parts r d) := by
  have h := A.rank_loss ∅ y ⊥ r d
  rw [erase_empty] at h
  exact h

theorem probe_rank (r : I → ℤ) (d : ℤ) (y z : K) :
    finrank K (A.probe r d y) = finrank K (A.probe r d z) :=
  Nat.add_right_cancel ((A.growth r d y).trans (A.growth r d z).symm)

theorem full (r : I → ℤ) (y : K) : ∃ d, A.probe r d y = A.plane y := by
  let n := finrank K (A.plane y)
  let P (m : ℕ) := ∃ d, finrank K (A.probe r d y) = m
  have h : P (Nat.findGreatest P n) := Nat.findGreatest_spec
    (Submodule.finrank_mono (A.probe_le (r := r) (d := 0))) ⟨0,rfl⟩
  obtain ⟨d,hd⟩ := h
  refine ⟨d,le_antisymm A.probe_le ?_⟩
  intro x hx
  obtain ⟨e,he⟩ := A.lift r x hx
  rcases le_total e d with l|l
  · exact A.larger l he
  have ls := A.larger (y := y) (r := r) l
  have hl : finrank K (A.probe r e y) ≤ Nat.findGreatest P n := by
    by_contra! hg
    exact Nat.findGreatest_is_greatest hg (Submodule.finrank_mono A.probe_le) ⟨e,rfl⟩
  rwa [Submodule.eq_of_le_of_finrank_eq ls (le_antisymm (Submodule.finrank_mono ls)
    (hl.trans_eq hd.symm))]

theorem constant (y z : K) :
    finrank K (A.plane y) = finrank K (A.plane z) := by
  have comp (x t : K) : finrank K (A.plane x) ≤ finrank K (A.plane t) := by
    obtain ⟨d,h⟩ := A.full 0 x
    rw [← h,A.probe_rank _ _ x t]
    exact Submodule.finrank_mono A.probe_le
  exact le_antisymm (comp y z) (comp z y)

theorem rank_eq (y : K) : finrank K (A.plane y) = A.rank := A.constant _ _

end Motion

end MathLab.Recovery

