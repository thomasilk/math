module

public import MathLab.OuterDescent

@[expose] public section

noncomputable section
namespace MathLab.Outer
open Module ExpCycle ClosedTuples ElPaths Polynomial
open Complex (exp exp_add exp_neg exp_sub exp_ne_zero exp_zero)


/-- Starting with the field A, allow any finite number of simultaneous
rounds of exponentiation, taking logarithms and algebraic closure. -/
def tower : ℕ → IntermediateField ℚ ℂ
  | 0 => A
  | n+1 => stage (both (tower n))

def L : IntermediateField ℚ ℂ := iSup tower

theorem tower_mono : Monotone tower :=
  monotone_nat_of_le_succ fun _ _ h => inside_stage (input_both h)

theorem tower_closed (n : ℕ) : Full (tower n) := by
  cases n with
  | zero => exact fun _ h => algebraic_mem h
  | succ n => exact fun _ h => stage_closed h

theorem tower_rigid (hd : Discrepancy) (n : ℕ) : ∃ M, Rigid M (tower n) := by
  induction n with
  | zero => exact ⟨_,rigid_A hd⟩
  | succ n ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,h.expand⟩

variable {x : ℂ}
theorem in_tower : x ∈ iSup tower ↔ ∃ n, x ∈ tower n := by
  change x ∈ ((iSup tower : IntermediateField ℚ ℂ) : Set ℂ) ↔ _
  rw [IntermediateField.coe_iSup_of_directed tower_mono.directed_le,Set.mem_iUnion]
  rfl

theorem bound_terms {ι : Type} (T : Finset ι) (u : ι → ℂ) (h : ∀ i, u i ∈ iSup tower) :
    ∃ n, ∀ i ∈ T, u i ∈ tower n := by
  choose f hf using fun i => in_tower.mp (h i)
  obtain ⟨n,hn⟩ := (T.finite_toSet.image f).bddAbove
  exact ⟨n,fun i hi => tower_mono (hn (Set.mem_image_of_mem _ hi)) (hf i)⟩

/-- Algebraic operations cost no additional round. -/
theorem tower_full : Full (iSup tower) := by
  rintro t ⟨p,hp,he⟩
  let B : IntermediateField ℚ ℂ := iSup tower
  let u := p.map (algebraMap B ℂ)
  obtain ⟨n,hu⟩ := bound_terms u.support (fun i => u.coeff i) (fun i => by
    unfold u
    rw [Polynomial.coeff_map]
    exact (p.coeff i).property)
  have hh : u ∈ Polynomial.lifts (algebraMap (tower n) ℂ) := by
    apply (Polynomial.lifts_iff_coeff_lifts u).mpr
    intro i
    suffices h : u.coeff i ∈ tower n from ⟨⟨_,h⟩,rfl⟩
    by_cases hi : i ∈ u.support
    · exact hu i hi
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact zero_mem _
  obtain ⟨q,hq⟩ := hh
  change q.map (algebraMap (tower n) ℂ) = u at hq
  refine in_tower.mpr ⟨n, tower_closed n _ ⟨q,?_,?_⟩⟩
  · intro h0
    exact Polynomial.map_ne_zero (f := algebraMap B ℂ) hp
      (by change u = 0; rw [← hq,h0,Polynomial.map_zero])
  · rw [Polynomial.aeval_def,← Polynomial.eval_map,hq]
    unfold u
    rw [Polynomial.eval_map,← Polynomial.aeval_def]
    exact he

theorem tower_complete : Complete (iSup tower) := by
  refine ⟨tower_full,fun a => ?_⟩
  rw [in_tower,in_tower]
  exact ⟨fun ⟨n,h⟩ => ⟨n+1,exp_stage (input_both h)⟩,
    fun ⟨n,h⟩ => ⟨n+1,inside_stage (log_both h)⟩⟩

theorem tower_le {K : IntermediateField ℚ ℂ} (hc : Complete K) (ha : A ≤ K) (n : ℕ) : tower n ≤ K := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    have hh : both (tower n) ≤ K.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro x (h|h)
      · exact ih h
      · exact (hc.2 x).mpr (ih h)
    intro x hx
    apply hc.1
    refine extend_alg ?_ (mem_stage.mp hx)
    apply IntermediateField.adjoin_le_iff.mpr
    rintro a (ha|⟨b,hb,rfl⟩)
    · exact hh ha
    · exact (hc.2 _).mp (hh hb)


theorem least (K : IntermediateField ℚ ℂ) :
    L ≤ K ↔ A ≤ K ∧ ∀ n, tower n ≤ K := by
  have hA : A ≤ L := le_iSup tower 0
  exact ⟨fun h => ⟨hA.trans h,fun n => (le_iSup tower n).trans h⟩,
    fun h => iSup_le h.2⟩

theorem least_complete {K : IntermediateField ℚ ℂ} (h : Complete K) (ha : A ≤ K) :
    L ≤ K := iSup_le (tower_le h ha)

theorem L_rigid (hd : Discrepancy) : Rigid L.toSubmodule L := by
  refine ⟨le_rfl,fun a h => (tower_complete.2 a).mp h,?_⟩
  intro d h t ht
  obtain ⟨n,hn⟩ := in_tower.mp ht
  obtain ⟨M,r⟩ := tower_rigid hd n
  exact r.kill d (fun a ha => h _ (in_tower.mpr ⟨n,r.inside ha⟩)) _ hn

namespace Point
variable (p : Point x)
include p

theorem outside_tower (hd : Discrepancy) (n : ℕ) : x ∉ tower n := by
  induction n with
  | zero => exact p.outside_A hd
  | succ n ih =>
    intro h
    obtain ⟨_,r⟩ := tower_rigid hd n
    exact ih (p.descend hd r (tower_closed n) h)

theorem outside_L (hd : Discrepancy) : x ∉ L := by
  intro h
  obtain ⟨n,hn⟩ := in_tower.mp h
  exact p.outside_tower hd n hn

end Point

end MathLab.Outer

