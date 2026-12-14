import MathLab.FrameCounts
import MathLab.FramePartial

/-! Two families of subsets of the same label set. Only the first family
is visible after restricting the source. The unused d coordinates account
for directions sent to zero. -/
noncomputable section
namespace MathLab.Fill.Stars
open LinearMap Module Finset
open scoped InnerProductSpace Classical
namespace Two


abbrev Points (G : Type) [Fintype G] (k l x y d : ℕ) :=
  Index G k x 0 ⊕ Index G l y d

variable {G : Type} [Group G] [Fintype G] {k l x y d : ℕ}
local notation "I" => Points G k l x y d

def first : Finset I := live.disjSum ∅
def second : Finset I := (∅ : Finset (Index G k x 0)).disjSum live
def target : Finset I := live.disjSum live
def visible (L : Finset G) : Finset I := (hit L).disjSum ∅
def selected (g : G) : Finset I := (hit {g}).disjSum (hit {g})
def allowed : Finset I := (hit {1}).disjSum (liveᶜ)
def source : Finset I := (hit {1}).disjSum (hit {1} ∪ liveᶜ)

theorem sub_source : (selected 1 : Finset I) ⊆ source :=
  disjSum_mono (by rfl) subset_union_left

theorem sub_allowed : (allowed : Finset I) ⊆ source :=
  disjSum_mono (by rfl) subset_union_right

omit [Group G] in
theorem sub_hit (L : Finset G) : (hit L : Finset (Index G k x d)) ⊆ live :=
  fun _ h => (mem_sdiff.mp h).1

omit [Group G] in
theorem sub_target (g : G) : (selected g : Finset I) ⊆ target :=
  disjSum_mono (sub_hit _) (sub_hit _)

theorem visible_eq : (selected 1 ∩ allowed : Finset I) = visible {1} := by
  ext i
  rcases i with i|i
  · simp [selected,allowed,visible]
  · have hi : i ∈ hit {(1:G)} → i ∈ live := fun h => sub_hit _ h
    simpa [selected,allowed,visible] using hi

omit [Group G] in
theorem size_hidden : (liveᶜ : Finset (Index G l y d)).card = d := by
  rw [card_compl,size_index,size_live,Nat.add_sub_cancel_left]

theorem size_source : (source : Finset I).card = (selected 1 : Finset I).card + d := by
  have hd : Disjoint (hit {1} : Finset (Index G l y d)) liveᶜ :=
    disjoint_left.mpr fun _ hi hc => mem_compl.mp hc (sub_hit _ hi)
  rw [source,card_disjSum,card_union_of_disjoint hd,size_hidden,selected,card_disjSum,add_assoc]

theorem size_allowed : (allowed : Finset I).card =
    (hit {1} : Finset (Index G k x 0)).card + d := by
  rw [allowed,card_disjSum,size_hidden]

omit [Group G] in
theorem size_target : (target : Finset I).card =
    (Fintype.card G).choose k * x + (Fintype.card G).choose l * y := by
  rw [target,card_disjSum,size_live,size_live]

theorem hit_count :
    (Fintype.card G : ℝ) * (hit {1} : Finset (Index G k x d)).card =
    (k:ℝ) * ((Fintype.card G).choose k * x : ℕ) := by
  have h := total_rank (EuclideanSpace.basisFun (ι := Index G k x d) ℂ)
  rwa [coords_rank] at h

end Two

end MathLab.Fill.Stars
