module

public import MathLab.FieldStack
public import MathLab.CyclePolynomial

@[expose] public section

noncomputable section
namespace MathLab.ElPaths
open Module Complex ExpCycle ClosedTuples



variable {x y : ℂ} {M N : Submodule ℚ ℂ} {K : IntermediateField ℚ ℂ}

/-- Relative algebraic closure inside the complex numbers. -/
def Full (K : IntermediateField ℚ ℂ) : Prop := ∀ t : ℂ, IsAlgebraic K t → t ∈ K

theorem Full.transfer (hk : Full K) (hx : x ∈ K) (h : IsAlgebraic (alg x) y) : y ∈ K := by
  apply hk
  apply IsAlgebraic.tower_top_of_subalgebra_le (A := alg x) (B := K.toSubalgebra) _ h
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)

theorem Full.follow (hk : Full K) (e : Edge x y) : exp x ∈ K ↔ y ∈ K :=
  ⟨fun h => hk.transfer h e.backward,fun h => hk.transfer h e.forward⟩

theorem numbers_full : Full Numbers :=
  fun x h => mem_algebraicClosure_iff.mpr ((isIntegral_trans (R := ℚ) x h.isIntegral).isAlgebraic)

theorem numbers_rigid : Rigid ⊥ Numbers := by
  refine ⟨bot_le,fun x hx => ?_,fun d _ _ h => algebraic_zero d (mem_algebraicClosure_iff.mp h)⟩
  have hh : x = 0 := hx
  rw [hh,exp_zero]
  exact one_mem _

theorem stage_mono (h : M ≤ N) : stage M ≤ stage N := by
  intro x hx
  apply mem_stage.mpr
  refine extend_alg ?_ (mem_stage.mp hx)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro a (ha|⟨b,hb,rfl⟩)
  · exact IntermediateField.subset_adjoin ℚ _ (Or.inl (h ha))
  · exact IntermediateField.subset_adjoin ℚ _ (Or.inr (Set.mem_image_of_mem _ (h hb)))

/-- Each round allows algebraic operations, all exponentials and all
logarithms of values available at the start of that round. -/
def rounds : ℕ → IntermediateField ℚ ℂ
  | 0 => Numbers
  | n+1 => stage (both (rounds n))

/-- The substep with exponentials alone. -/
def half (n : ℕ) := stage (rounds n).toSubmodule

theorem lower (n : ℕ) : rounds n ≤ half n :=
  fun _ h => inside_stage h

theorem upper (n : ℕ) : half n ≤ rounds (n+1) :=
  stage_mono (fun _ h => input_both h)

theorem rounds_mono : Monotone rounds :=
  monotone_nat_of_le_succ (fun n => (lower n).trans (upper n))

theorem rounds_full (n : ℕ) : Full (rounds n) := by
  cases n with
  | zero => exact numbers_full
  | succ n => exact fun _ h => stage_closed h

theorem rounds_rigid (n : ℕ) : ∃ M, Rigid M (rounds n) := by
  induction n with
  | zero => exact ⟨_,numbers_rigid⟩
  | succ n ih =>
    obtain ⟨M,hM⟩ := ih
    exact ⟨_,hM.expand⟩

/-- Exponentiating any input from the full step stays inside its
exponential-only part, including for rational multiples of logarithms. -/
theorem exp_input {n : ℕ} (h : x ∈ both (rounds n)) : exp x ∈ half n := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ha|ha
    · exact exp_stage (N := (rounds n).toSubmodule) ha
    · exact lower n ha
  | zero => rw [exp_zero]; exact one_mem _
  | add a b _ _ ha hb => rw [exp_add]; exact mul_mem ha hb
  | smul q a _ ha =>
    apply stage_closed
    apply IsAlgebraic.of_pow q.den_pos
    have hu : (q.den : ℂ) * (q : ℂ) = q.num := by exact_mod_cast q.den_mul_eq_num
    rw [← exp_nat_mul,Rat.smul_def,← mul_assoc,hu,exp_int_mul]
    exact member_alg ((half n).toSubfield.zpow_mem ha q.num)

end MathLab.ElPaths

