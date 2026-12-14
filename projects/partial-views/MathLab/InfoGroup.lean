module

public import MathLab.InfoOptimal
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Hom.Defs

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Groups

variable [Group A]

omit [Fintype A] in
theorem latin : Latin (fun x y : A => x * y) :=
  ⟨fun _ _ _ h => mul_left_cancel h, fun _ _ _ h => mul_right_cancel h⟩

/-- The subgroup preserving a set under left translation. -/
def stabilizer (s : Finset A) : Subgroup A where
  carrier := {g | ∀ x, g * x ∈ s ↔ x ∈ s}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro g h hg hh x
    rw [mul_assoc, hg _, hh _]
  inv_mem' := by
    intro g hg x
    have e := (hg (g⁻¹ * x)).symm
    simpa using e

def letters (H : Subgroup A) : Finset A := univ.filter (· ∈ H)

@[simp] theorem mem_letters {H : Subgroup A} {x : A} : x ∈ letters H ↔ x ∈ H := by
  simp [letters]

theorem ne (H : Subgroup A) : (letters H).Nonempty := ⟨1, mem_letters.mpr H.one_mem⟩

theorem square (H : Subgroup A) : Square (fun x y : A => x * y) (letters H) := by
  refine ⟨ne H, congrArg Finset.card ?_⟩
  ext z
  rw [mem_entries, mem_letters]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact H.mul_mem (mem_letters.mp hx) (mem_letters.mp hy)
  · intro hz
    exact ⟨1, mem_letters.mpr H.one_mem, z, mem_letters.mpr hz, one_mul z⟩

/-- The rows of a square are a translate of their stabilizer.
No commutativity assumption occurs. -/
theorem translate {s : Finset A} (hs : Square (fun x y : A => x * y) s)
    {a : A} (ha : a ∈ s) : s = (letters (stabilizer s)).image (a * ·) := by
  have row {x : A} (hx : x ∈ s) : s.image (x * ·) = s.image (a * ·) :=
    (hs.row latin hx).trans (hs.row latin ha).symm
  have col : s.image (a * ·) = s.image (· * a) :=
    (hs.row latin ha).trans (hs.col latin ha).symm
  ext x
  constructor
  · intro hx
    refine mem_image.mpr ⟨a⁻¹ * x, mem_letters.mpr ?_, mul_inv_cancel_left _ _⟩
    intro y
    have he : x * y ∈ s.image (a * ·) ↔ y ∈ s := by
      rw [← row hx]
      simp
    rw [mul_assoc]
    refine Iff.trans ?_ he
    constructor
    · intro h
      exact mem_image.mpr ⟨_, h, mul_inv_cancel_left _ _⟩
    · intro h
      obtain ⟨z, hz, hz'⟩ := mem_image.mp h
      rwa [← hz', inv_mul_cancel_left]
  · intro hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    have hga : g * a ∈ s := ((mem_letters.mp hg : g ∈ stabilizer s) a).mpr ha
    have hm : a * (g * a) ∈ s.image (· * a) := col ▸ mem_image.mpr ⟨_, hga, rfl⟩
    obtain ⟨z, hz, he⟩ := mem_image.mp hm
    rw [← mul_assoc] at he
    rwa [← mul_right_cancel he]

variable {R : I → Type} [∀ i, Fintype (R i)] [∀ i, Group (R i)]
    (f : ∀ i, A →* R i) (c : I → ℝ)

omit [Fintype A] [(i : I) → Fintype (R i)] in
/-- A product of a fixed letter and a set has the same score as that set. -/
theorem translate_score (a : A) (s : Finset A) :
    countScore (fun i => ⇑(f i)) c (s.image (a * ·)) =
      countScore (fun i => ⇑(f i)) c s := by
  rw [countScore, countScore, card_image_of_injective _ (latin.row a)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have he : (s.image (a * ·)).image (f i) = (s.image (f i)).image (f i a * ·) := by
    simp only [image_image, comp_def, map_mul]
  rw [he, card_image_of_injective _ (latin.row (f i a))]

omit [Fintype A] [Fintype I] [(i : I) → Fintype (R i)] in
theorem compatible :
    Compatible (fun i => ⇑(f i)) (fun x y => x * y) (fun _ x y => x * y) :=
  ⟨latin, fun _ => latin, fun i => map_mul (f i)⟩

/-- Entropic Brascamp–Lieb for homomorphisms of arbitrary finite groups. -/
theorem optimal (hc : ∀ i, 0 ≤ c i) :
    ∃ H : Subgroup A, ∀ p : Law A, score (fun i => ⇑(f i)) c p ≤
      countScore (fun i => ⇑(f i)) c (letters H) := by
  obtain ⟨s, hs, _, h, _⟩ := (compatible f).optimal hc
  obtain ⟨a,ha⟩ := hs.ne
  refine ⟨stabilizer s, fun p => (h p).trans_eq ?_⟩
  exact (congrArg (countScore (fun i => ⇑(f i)) c) (translate hs ha)).trans
    (translate_score f c a _)

theorem test (hc : ∀ i, 0 ≤ c i) (d : ℝ) :
    (∀ p, score (fun i => ⇑(f i)) c p ≤ d) ↔
    (∀ H : Subgroup A, countScore (fun i => ⇑(f i)) c (letters H) ≤ d) := by
  constructor
  · exact fun h H => (count_le _ c hc (ne H)).trans (h _)
  · intro h p
    obtain ⟨H, he⟩ := optimal f c hc
    exact (he p).trans (h H)

end Groups

end MathLab.FiniteInfo

