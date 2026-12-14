module

public import MathLab.CodeSolution
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

noncomputable section
namespace MathLab.LogCode
open Module ExpCycle ClosedTuples


open Function Complex Polynomial
variable {ι : Type} {p : ι → ι} {a : ι → ℕ} {i j : ι}
local notation "F" => Liouvillian

theorem FiniteOrbits.repeat (hp : FiniteOrbits p) (i : ι) :
    ∃ k l : ℕ, k < l ∧ p^[k] i = p^[l] i := by
  let _ := (hp i).to_subtype
  obtain ⟨k,l,hn,h⟩ := Finite.exists_ne_map_eq_of_infinite
    (Set.rangeFactorization (fun n : ℕ => p^[n] i))
  have he : p^[k] i = p^[l] i := congrArg Subtype.val h
  rcases hn.lt_or_gt with h|h
  · exact ⟨k,l,h,he⟩
  · exact ⟨l,k,h,he.symm⟩

def number (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) : ℂ := value hp a i
def offset (i : ℕ) : F := i+2

theorem nonzero (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) :
    number hp a i ≠ 0 := ofReal_ne_zero.mpr (value_pos hp a i).ne'

theorem read_exp (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) :
    exp (number hp a i) = number hp a (p i) + (offset (a i) : ℂ) := by
  unfold number
  rw [← ofReal_exp,value_exp,ofReal_add,ofReal_add,ofReal_ofNat,ofReal_natCast]
  rfl

theorem edge (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) :
    Edge (number hp a i) (number hp a (p i)) := by
  refine Edge.of_poly (p := X + C (a i + 2 : Numbers)) (nonzero hp a _) (nonzero hp a _)
    (by rw [natDegree_X_add_C]; exact one_ne_zero) ?_
  rw [map_add,aeval_X,aeval_C]
  exact read_exp hp a i

theorem returning {z : ι → ℂ} (e : ∀ i, Edge (z i) (z (p i)))
    {k l : ℕ} (h : k < l) (he : p^[k] i = p^[l] i) : z (p^[k] i) ∈ universePoints := by
  let u := fun n => z (p^[n] i)
  let S := u '' Set.Ico k l
  have hk : u k ∈ S := ⟨k,⟨le_rfl,h⟩,rfl⟩
  have hl : u k = u l := congrArg z he
  have hs (n : ℕ) : Edge (u n) (u (n+1)) := by
    unfold u
    rw [iterate_succ_apply']
    exact e _
  refine ⟨S,⟨(Set.finite_Ico k l).image u,?_,?_⟩,hk⟩
  · rintro _ ⟨n,⟨h1,h2⟩,rfl⟩
    refine ⟨u (n+1),?_,hs n⟩
    rcases Nat.eq_or_lt_of_le h2 with hn|hn
    · change u n.succ ∈ S
      rwa [hn,← hl]
    · exact ⟨n+1,⟨by omega,hn⟩,rfl⟩
  · rintro _ ⟨n,⟨h1,h2⟩,rfl⟩
    by_cases hnk : n = k
    · refine ⟨u (l-1),⟨l-1,⟨by omega,by omega⟩,rfl⟩,?_⟩
      rw [hnk,hl]
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ l)] using hs (l-1)
    · refine ⟨u (n-1),⟨n-1,⟨by omega,by omega⟩,rfl⟩,?_⟩
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hs (n-1)

theorem number_outside (hd : Discrepancy) (hp : FiniteOrbits p) (a : ι → ℕ) (i : ι) :
    number hp a i ∉ F := by
  intro hi
  have hh (n : ℕ) : number hp a (p^[n] i) ∈ F := by
    induction n with
    | zero => exact hi
    | succ n ih =>
      have he := (Liouvillian_complete.2 _).mp ih
      rw [read_exp] at he
      rw [iterate_succ_apply']
      simpa using Liouvillian.sub_mem he (offset (a (p^[n] i))).property
  obtain ⟨k,l,h,he⟩ := hp.repeat i
  exact transcendental_on_diagram hd (returning (edge hp a) h he) (member_alg (hh k))

end MathLab.LogCode

