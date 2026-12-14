module

public import MathLab.CycleConstants
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

@[expose] public section

noncomputable section
namespace MathLab.ExpCycle
open Complex Module

/-- The subfields allowed for the intersection defining Liouvillian. All complex
logarithms are included, without a choice of branch. -/
def Complete (F : IntermediateField ℚ ℂ) : Prop :=
  (∀ x : ℂ, IsAlgebraic F x → x ∈ F) ∧ (∀ x : ℂ, x ∈ F ↔ exp x ∈ F)

/-- The smallest relatively algebraically closed subfield containing the rationals
and closed under both exponentiation and every branch of logarithms. -/
def Liouvillian : IntermediateField ℚ ℂ := sInf {F | Complete F}

theorem Liouvillian_min {F : IntermediateField ℚ ℂ} (h : Complete F) : Liouvillian ≤ F :=
  sInf_le (s := {F | Complete F}) h

theorem Liouvillian_complete : Complete Liouvillian := by
  constructor
  · intro x hx
    apply IntermediateField.mem_sInf.mpr
    intro F hF
    have H : Complete F := hF
    exact H.1 x (IsAlgebraic.tower_top_of_subalgebra_le
      (A := Liouvillian.toSubalgebra) (B := F.toSubalgebra) (Liouvillian_min H) hx)
  · intro x
    unfold Liouvillian
    rw [IntermediateField.mem_sInf, IntermediateField.mem_sInf]
    exact ⟨fun h F hF => ((show Complete F from hF).2 x).mp (h F hF),
      fun h F hF => ((show Complete F from hF).2 x).mpr (h F hF)⟩

/-- Membership means that a number can be added to any good set at the cost of
adjoining some more constants while preserving the good-set properties. -/
def Available {ι : Type} (z : ι → ℂ) (t : ℂ) : Prop :=
  ∀ K, Good z K → ∃ L, Good z L ∧ K ⊆ L ∧ t ∈ L

variable {ι : Type} {z : ι → ℂ} {x y : ℂ}

theorem available_zero (z : ι → ℂ) (h : ∀ d : Delta, d x = 0) : Available z x :=
  fun K g => ⟨insert x K, g.insert (fun d _ => h d), Set.subset_insert x K, Set.mem_insert _ _⟩

theorem Available.unary (hx : Available z x) (h : ∀ d : Delta, d x = 0 → d y = 0) :
    Available z y := by
  intro K g
  obtain ⟨L, u, a, b⟩ := hx K g
  exact ⟨insert y L, u.insert (fun d hd => h d (hd _ b)), a.trans (Set.subset_insert _ _),
    Set.mem_insert _ _⟩

theorem Available.binary (hx : Available z x) (hy : Available z y)
    {t : ℂ} (h : ∀ d : Delta, d x = 0 → d y = 0 → d t = 0) : Available z t := by
  intro K g
  obtain ⟨L,u,a,b⟩ := hx K g
  obtain ⟨M,v,f,e⟩ := hy L u
  exact ⟨insert t M, v.insert (fun d hd => h d (hd _ (f b)) (hd _ e)),
    (a.trans f).trans (Set.subset_insert _ _), Set.mem_insert _ _⟩

def availableField (z : ι → ℂ) : IntermediateField ℚ ℂ where
  carrier := {t | Available z t}
  zero_mem' := available_zero z fun _ => map_zero _
  one_mem' := available_zero z fun d => d.map_one_eq_zero
  add_mem' := fun hx hy => Available.binary hx hy fun d hx hy => by rw [map_add, hx, hy, add_zero]
  mul_mem' := fun hx hy => Available.binary hx hy fun d hx hy => by
    rw [d.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  inv_mem' := fun _ hx => Available.unary hx fun d h => by rw [d.leibniz_inv, h, smul_zero]
  algebraMap_mem' := fun r => available_zero z fun d => d.map_algebraMap r

theorem gather {α : Type*} (T : Finset α) (f : α → ℂ) (h : ∀ i, Available z (f i))
    {K : Set ℂ} (g : Good z K) : ∃ L, Good z L ∧ K ⊆ L ∧ ∀ i ∈ T, f i ∈ L := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨K, g, Set.Subset.rfl, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨L,u,p,q⟩ := ih
    obtain ⟨M,v,b,e⟩ := h a L u
    refine ⟨M, v, p.trans b, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact e
    · exact b (q _ hi)

theorem available_algebraic (z : ι → ℂ) (hx : IsAlgebraic (availableField z) x) :
    Available z x := by
  let F := availableField z
  let P := minpoly F x
  let f (i : ℕ) := algebraMap F ℂ (P.coeff i)
  intro K g
  obtain ⟨L,u,a,b⟩ := gather P.support f (fun i => (P.coeff i).property) g
  refine ⟨insert x L, u.insert ?_, a.trans (Set.subset_insert _ _), Set.mem_insert _ _⟩
  intro d hd
  refine root_zero d x hx ?_
  intro i
  by_cases hi : i ∈ P.support
  · exact hd _ (b i hi)
  · change d (algebraMap F ℂ (P.coeff i)) = 0
    rw [Polynomial.notMem_support_iff.mp hi, map_zero, map_zero]

theorem Coordinates.constants [Finite ι] (c : Coordinates z) (hd : Discrepancy) :
    Liouvillian ≤ availableField z := by
  apply Liouvillian_min
  refine ⟨fun _ h => available_algebraic z h, ?_⟩
  intro x
  change Available z x ↔ Available z (exp x)
  constructor
  · intro hx K g
    obtain ⟨L,u,a,b⟩ := hx K g
    exact ⟨_, c.append_exp hd u b, a.trans (Set.subset_insert _ _), Set.mem_insert _ _⟩
  · intro hx K g
    obtain ⟨L,u,a,b⟩ := hx K g
    exact ⟨_, c.append_log hd u b, a.trans (Set.subset_insert _ _), Set.mem_insert _ _⟩

end MathLab.ExpCycle

