module

public import MathLab.RecoverAreaStep

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {m : ℕ}
    {P : Space K I} {y : K}

/-- Build an optimal model one direction at a time, always selecting the
first level at which the yet-uncovered part of P becomes available. -/
theorem enlarge (h : covers r m) (hy : y ∉ s) (A : Motion K I)
    (hp : A.plane y ≤ P) (ha : A.price s W r ≤ area s W r m y (A.plane y)) :
    ∃ B : Motion K I, B.plane y = P ∧ B.price s W r = area s W r m y P := by
  by_cases hf : P ≤ A.plane y
  · have he := le_antisymm hp hf
    exact ⟨A,he, (le_antisymm ha (lower_area h A s W y)).trans (by rw [he])⟩
  obtain ⟨t,ht,⟨x,hx,hn,hi⟩,hl⟩ := enter h s W y hf
  have hadd := area_step hp hx hn ht hi hl
  rw [fiber_fresh hy] at hi
  obtain ⟨f,hf',rfl⟩ := hi
  have he := Motion.extended_plane hn
  have hp' : (A.extend f).plane y ≤ P := by
    rw [he]
    exact sup_le hp ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  have ha' : (A.extend f).price s W r ≤ area s W r m y ((A.extend f).plane y) := by
    rw [he,hadd]
    exact (extend_bound hn hf').trans (add_le_add_left ha _)
  exact enlarge h hy (A.extend f) hp' ha'
termination_by finrank K P - A.rank
decreasing_by
  have hh := Submodule.finrank_mono hp'
  rw [Motion.rank_eq,Motion.extended_rank hn] at hh
  rw [Motion.extended_rank hn]
  omega

theorem prescribed (h : covers r m) (hy : y ∉ s) (P : Space K I) (W : Reports K I) :
    ∃ A : Motion K I, A.plane y = P ∧ A.price s W r = area s W r m y P := by
  obtain ⟨A,ha,hb⟩ := first_model h s W y
  exact enlarge h hy A (by rw [ha]; exact bot_le) (by rw [ha,hb])

/-- Exact minimum prescribed-value price, computed entirely from linear
interpolation. For a sampled point, first leave it out, then add back
its known mismatch. -/
def forced (s : Finset K) (W : Reports K I) (r : I → ℤ) (m : ℕ)
    (y : K) (P : Space K I) : ℤ :=
  area (s.erase y) W r m y P + if y ∈ s then (missing P (W y):ℤ) else 0

theorem price_split (A : Motion K I) (s : Finset K) (W : Reports K I)
    (r : I → ℤ) (y : K) :
    A.price s W r = A.price (s.erase y) W r +
      if y ∈ s then (missing (A.plane y) (W y):ℤ) else 0 := by
  by_cases hy : y ∈ s
  · rw [ite_eq_left hy,Motion.price,Motion.price,Motion.errors,Motion.errors,
      add_assoc,← Nat.cast_add,sum_erase_add _ _ hy]
  rw [ite_eq_right hy,add_zero,erase_eq_of_notMem hy]

theorem forced_optimum (h : covers r m) (s : Finset K) (W : Reports K I)
    (y : K) (P : Space K I) :
    (∃ A : Motion K I, A.plane y = P ∧ A.price s W r = forced s W r m y P) ∧
    ∀ B : Motion K I, B.plane y = P → forced s W r m y P ≤ B.price s W r := by
  constructor
  · obtain ⟨A,ha,hb⟩ := prescribed h (notMem_erase y s) P W
    exact ⟨A,ha,by rw [price_split A _ _ _ y,ha,hb,forced]⟩
  · rintro B rfl
    rw [price_split B _ _ _ y,forced]
    exact add_le_add_left (lower_area h B (s.erase y) W y) _

end MathLab.Recovery

