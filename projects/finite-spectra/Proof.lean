import Questions
import MathLab.PoleSharp
import MathLab.PoleWireRange

/-! Bridges from the independent problem statements to the proof modules. -/
noncomputable section
namespace Proof
open Questions MathLab MathLab.Pole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem tau_eq (T : E →L[ℂ] E) (m : ℕ) : tau T m = lowerRate (T^m) := by
  simp only [tau, pow_mul, lowerRate, MathLab.rate]

omit [CompleteSpace E] in
private theorem listed (S : E →L[ℂ] E) (L : Multiset ℂ) : lists S L ↔ realizes S L := by
  unfold lists realizes
  refine forall_congr' (fun b => forall_congr' (fun hb => ?_))
  exact and_congr Iff.rfl (and_congr (iff_congr
    (show Module.End.HasEigenvalue S.toLinearMap b ↔ b ∈ eig S from
      ⟨fun h => ⟨hb,h⟩,fun h => h.2⟩) Iff.rfl) Iff.rfl)

private theorem origin (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x y : E) :
    starts T ξ x y ↔ over T ξ x y := by
  rw [starts,over,←Quasi.iff_radius_zero]
  rfl

variable (T : E →L[ℂ] E) (ξ : E →L[ℂ] ℂ) (x y v : E) (L M : Multiset ℂ)

theorem finite_lists : FiniteLists T ξ x := by
  simp only [FiniteLists,listed,origin,←Quasi.iff_radius_zero]
  intro h
  exact ⟨finite_list h ξ x,(finite_spectrum h ξ x).trans (centers h ξ x)⟩

theorem rank_one_test : RankOneTest T := by
  simp only [RankOneTest,←Quasi.iff_radius_zero]
  exact fun h hi => version h hi

theorem same_measurement : SameMeasurement T ξ := by
  simp only [SameMeasurement,←Quasi.iff_radius_zero]
  exact fun h hi => fixed_functional h hi ξ

theorem family_rule : FamilyRule T ξ x y v := by
  simp only [FamilyRule,origin]
  exact fun hx => same_family hx

theorem readings : Readings T ξ x y L := by
  simp only [Readings,origin,listed,←Quasi.iff_radius_zero]
  intro h hx hl
  have he : realizes (Pole.add T ξ x) L ↔ assigned T ξ x y (index L) :=
    ⟨fun ha => (index_iff h hl).mpr ⟨hx,ha⟩,fun ha => ((index_iff h hl).mp ha).2⟩
  exact ⟨he.trans (coefficients h hx _ (index_zero L)),fun ha => (he.mp ha).2⟩

theorem replacement : Replacement T ξ x L M := by
  simp only [Replacement,listed,←Quasi.iff_radius_zero]
  exact fun h hl hx hm => replace_list h hl hx hm

theorem shorter : Shorter T ξ x L M := by
  simp only [Shorter,listed,←Quasi.iff_radius_zero]
  exact fun h hl hx hm he => Pole.shorter h hl hx hm he

theorem all_choices : AllChoices T ξ x v M := by
  simp only [AllChoices,listed,←Quasi.iff_radius_zero]
  exact fun h hm hv he w => (Pole.all_choices h hm hv he w).trans mem_hidden

theorem trace_difference : Trace T ξ x v L M := by
  simp only [Trace,listed,←Quasi.iff_radius_zero]
  exact fun h hl hx hm hv hr => trace_change h hl hx hm hv hr

theorem unique_start : UniqueStart T ξ x := by
  simp only [UniqueStart,origin,←Quasi.iff_radius_zero]
  exact fun h hi => (finite_spectrum h ξ x).trans (finite_unique h hi ξ x)

theorem unique_choice : UniqueChoice T ξ x L M := by
  simp only [UniqueChoice,listed,←Quasi.iff_radius_zero]
  intro h hi hl hx hm
  exact ⟨(replace_list h hl hx hm).trans ((single_test _ _ _).symm.trans (observed hi ξ x _)),
    exact_replacement h hi hl hx hm⟩

theorem accounting : Accounting T ξ x y L := by
  simp only [Accounting,origin,listed,←Quasi.iff_radius_zero]
  exact fun h hi hx hl he n => ⟨level_count h hi hx hl he n,finite_null hi ξ y _,
    finite_null hi ξ x _,balance h hi hx hl he n⟩

theorem square_zero : SquareZero T ξ x L M := by
  simp only [SquareZero,listed,←Quasi.iff_radius_zero]
  exact fun h hi hx hf hl he hm => square_assignment h hi hx hf hl he hm

theorem orbit : Orbit T ξ x y L := by
  simp only [Orbit,origin,listed,←Quasi.iff_radius_zero]
  exact fun h hi hx hl he _ hc hs => orbit_test h hi hx hl he hc hs

theorem preservation : Preservation T ξ x v L M := by
  simp only [Preservation,listed,←Quasi.iff_radius_zero]
  intro h hi hl hx hm hv hr V hc hs
  have ha := fun hle => shared_mono h hi hl hx hm hv hr hle hc hs
  exact ⟨ha,fun he => ⟨ha he.le,shared_mono h hi hm hv hl hx (related.symm hr) he.ge hc hs⟩⟩

theorem exponential (m : ℕ) : Exponential T ξ x L m := by
  intro hm
  obtain _|d := m
  · omega
  rw [tau_eq,listed]
  exact fun h hl hx hf => deflated h hl hx hf

theorem common (m : ℕ) : Common T ξ x L m := by
  intro hm
  obtain _|d := m
  · omega
  rw [tau_eq,listed]
  exact fun h hi hx hf hl he hd => Pole.shared h hi hx hf hl he hd

theorem trace_test : TraceTest T ξ x L := by
  simp only [TraceTest,tau_eq,listed]
  exact fun h hi hx hf hl he hd => trace_detects h hi hx hf hl he hd

theorem all_sizes : AllSizes := by
  simp only [AllSizes,origin,listed,←Quasi.iff_radius_zero]
  have h : Quasi base := wire_quasi _
  have he (b : Pole.Seq) : Quasi (Pole.add base sensor (cable b)) := by
    rw [base_wire]
    exact wire_quasi b
  refine ⟨base,sensor,h,base_inj,sensor_ne,fun k => ⟨cable (unit k),he _,?_⟩,
    ⟨cable 0,he _,?_⟩⟩
  · intro l hl
    exact (possible h base_inj (he (unit k)) hl).trans (by rw [base_wire];exact finite_room _ _)
  intro l hl
  exact (at_center h base_inj (he 0) hl).mpr (by rw [base_wire];exact infinite_room _)

set_option maxHeartbeats 850000 in
theorem boundary (m k : ℕ) : Boundary m k := by
  intro hm
  obtain _|d := m
  · omega
  refine ⟨Pole.Dual, inferInstance,inferInstance,inferInstance,forward d k,gauge d k,point k,?_⟩
  simp only [fullExample,tau_eq,origin,listed,←Quasi.iff_radius_zero]
  have ht := forward_quasi d k
  have hi := forward_inj d k
  have hy := gauge_center d k
  refine ⟨dual_infinite,ht,hi,gauge_ne d k,observable d k,cost_exact d k,point_ne k,hy,?_⟩
  intro l hl
  exact ⟨(possible ht hi hy hl).trans (gauge_room d k _),gauge_choices d k hl,
    fun _ hx he => sharp_list d k hl hx he⟩

#print axioms finite_lists
#print axioms rank_one_test
#print axioms same_measurement
#print axioms family_rule
#print axioms readings
#print axioms replacement
#print axioms shorter
#print axioms all_choices
#print axioms trace_difference
#print axioms unique_start
#print axioms unique_choice
#print axioms accounting
#print axioms square_zero
#print axioms orbit
#print axioms preservation
#print axioms exponential
#print axioms common
#print axioms trace_test
#print axioms all_sizes
#print axioms boundary

end Proof
