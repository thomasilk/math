module

public import MathLab.InfoBlocks
public import MathLab.InfoGroup

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Groups

variable [Group A] {R : I → Type} [∀ i, Fintype (R i)] [∀ i, Group (R i)]
    (f : ∀ i, A →* R i) {c d : I → ℝ}

def core (hc : ∀ i, 0 ≤ c i) : Subgroup A where
  carrier := {x | x ∈ block (fun i => ⇑(f i)) c (1 : A)}
  one_mem' := (compatible f).self _ _
  mul_mem' := by
    intro x y hx hy
    exact (show x * y ∈ block (fun i => ⇑(f i)) c (1 : A) from by
      simpa using (compatible f).congr hc
        (x := 1) (y := 1) (x' := x) (y' := y) hx hy)
  inv_mem' := by
    intro x hx
    change x⁻¹ ∈ block _ _ 1
    have h1 : (1 : A) ∈ block (fun i => ⇑(f i)) c x⁻¹ := by
      simpa using (compatible f).congr hc ((compatible f).self c x⁻¹)
        (y := 1) (y' := x) hx
    rw [(compatible f).eq_block hc h1]
    exact (compatible f).self _ _

theorem letters_core (hc : ∀ i, 0 ≤ c i) :
    letters (core f hc) = block (fun i => ⇑(f i)) c 1 := by
  ext x
  rw [mem_letters]
  rfl

theorem normal (hc : ∀ i, 0 ≤ c i) : (core f hc).Normal := by
  constructor
  intro n hn g
  change n ∈ block (fun i => ⇑(f i)) c 1 at hn
  change g * n * g⁻¹ ∈ block (fun i => ⇑(f i)) c 1
  have k := compatible f
  simpa using k.congr hc (k.congr hc (k.self c g) hn) (k.self c g⁻¹)

theorem antitone (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) (hcd : ∀ i, c i ≤ d i) :
    core f hd ≤ core f hc := (compatible f).refine hc hcd 1

theorem core_best (hc : ∀ i, 0 ≤ c i) (p : Law A) :
    score (fun i => ⇑(f i)) c p ≤ countScore (fun i => ⇑(f i)) c (letters (core f hc)) := by
  rw [letters_core]
  exact (compatible f).block_best hc _ p

/-- For an arbitrary finite group it suffices to test normal subgroups. -/
theorem test_normal (hc : ∀ i, 0 ≤ c i) (z : ℝ) :
    (∀ p, score (fun i => ⇑(f i)) c p ≤ z) ↔
    (∀ H : Subgroup A, H.Normal → countScore (fun i => ⇑(f i)) c (letters H) ≤ z) := by
  constructor
  · exact fun h H _ => (count_le _ c hc (ne H)).trans (h _)
  · exact fun h p => (core_best f hc p).trans (h _ (normal f hc))

/-- Equality at any higher prices confines the input to a coset. -/
theorem best_coset (hc : ∀ i, 0 ≤ c i) (hcd : ∀ i, c i ≤ d i)
    {p : Law A} (hp : Best (fun i => ⇑(f i)) d p) {x y : A}
    (hx : 0 < p x) (hy : 0 < p y) : x⁻¹ * y ∈ core f hc := by
  have hb := (compatible f).refine hc hcd x
    (mem_block.mpr ⟨p,hp,Law.mem_supp.mpr hx,Law.mem_supp.mpr hy⟩)
  change x⁻¹ * y ∈ block (fun i => ⇑(f i)) c 1
  simpa using (compatible f).congr hc ((compatible f).self c x⁻¹) hb

end Groups

end MathLab.FiniteInfo

