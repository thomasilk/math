module

public import MathLab.TwinSplit
public import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


open OAI.NumberTheory.Transcendence.FieldDerivation

/-- The following fact about fields is independent of the exponential.
A transcendental element of L over K can be moved by a derivation of C
which kills K and preserves L. We use the released OpenAI lemma
extend_derivation twice. The second invocation takes an empty tuple. -/
theorem move_in (h : K ≤ L) (hk : Full K) (hx : x ∈ L) (hn : x ∉ K) :
    ∃ d : Delta, (∀ a ∈ K, d a = 0) ∧ (∀ a ∈ L, d a ∈ L) ∧ d x = 1 := by
  let _ : Algebra K L := (IntermediateField.inclusion h).toAlgebra
  let _ : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let t : L := ⟨x,hx⟩
  have hi : AlgebraicIndependent K (fun _ : Unit => t) := by
    apply algebraicIndependent_unique_type_iff.mpr
    exact fun ht => hn (hk _ (ht.algHom (IsScalarTower.toAlgHom K L ℂ)))
  obtain ⟨D,h0,h1⟩ := extend_derivation hi (0 : Derivation ℚ K K) (fun _ => 1)
  have hem : AlgebraicIndependent L (fun _ : Empty => (0 : ℂ)) := algebraicIndependent_empty_type
  obtain ⟨d,he,_⟩ := extend_derivation hem D (fun _ => 0)
  refine ⟨d,?_,?_,?_⟩
  · intro a ha
    let a' : K := ⟨a,ha⟩
    change d (algebraMap L ℂ (algebraMap K L a')) = 0
    rw [he,h0]
    exact map_zero _
  · intro a ha
    rw [show d a = (D ⟨a,ha⟩ : ℂ) from he ⟨a,ha⟩]
    exact Subtype.property _
  · change d (algebraMap L ℂ t) = 1
    rw [he,show D t = 1 from h1 (),map_one]

/-- There are enough derivations killing the full log tower to detect
any element of the upward tower not in the original field. The derivatives
of all the coefficients remain in the upward tower. -/
theorem move_up (r : Rigid M K) (hd : Discrepancy) (hk : Full K)
    (hx : x ∈ up K) (hn : x ∉ K) :
    ∃ d : Delta, (∀ a ∈ down K, d a = 0) ∧ (∀ a ∈ up K, d a ∈ up K) ∧ d x = 1 := by
  obtain ⟨d,h0,h1,h2⟩ := move_in (le_up K) hk hx hn
  obtain ⟨e,he,hh⟩ := split_derivation r hd hk d h0
  exact ⟨e,hh,fun a ha => by rw [he _ ha]; exact h1 a ha,(he _ hx).trans h2⟩

end MathLab.Towers

