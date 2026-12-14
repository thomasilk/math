import MathLab.PoleReadings

/-! Disjoint families, each organized by degree. For a prescribed normalized polynomial in one family there is a unique vector. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def assigned (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x y : H) (p : ℂ[X]) : Prop :=
  over T φ x y ∧ ∀ z, det T φ x z = det T φ y z * p.eval z

variable [CompleteSpace H] {p q : ℂ[X]}

theorem finite_unique (h : Quasi T) (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (x : H) :
    (eig (add T φ x)).Finite ↔ ∃! y : H, over T φ x y := by
  rw [centers h]
  exact ⟨by rintro ⟨y,hy⟩; exact ⟨y,hy,fun _ hv => unique h hin hv hy⟩,fun hv => hv.exists⟩

theorem assigned.unique_poly (h : Quasi T) (hp : assigned T φ x y p)
    (hq : assigned T φ x y q) : p = q := by
  apply Polynomial.funext
  intro z
  exact mul_left_cancel₀ ((center_iff h).mp hp.1.1 z) ((hp.2 z).symm.trans (hq.2 z))

theorem assigned.unique_level (h : Quasi T) (hp : assigned T φ x y p)
    (hk : atLevel T φ x y k) : code (add T φ y) φ (x-y) k = p :=
  assigned.unique_poly h ⟨hp.1,atLevel.factor h hp.1.1 hk⟩ hp

theorem exists_poly (h : Quasi T) (ho : over T φ x y) :
    ∃! p : ℂ[X], assigned T φ x y p := by
  obtain ⟨k,hk⟩ := ho.2
  exact ⟨_,⟨ho,atLevel.factor h ho.1 hk⟩,
    fun _ hq => (assigned.unique_level h hq hk).symm⟩

theorem assigned.degree (h : Quasi T) (hin : Function.Injective T)
    (hp : assigned T φ x y p) (n : ℕ) :
    atLevel T φ x y n ↔ p.natDegree ≤ n := by
  obtain ⟨k,hk⟩ := hp.1.2
  rw [← assigned.unique_level h hp hk]
  exact exact_degree hin _ _ hk n

theorem assigned.unique_vector (h : Quasi T) (hin : Function.Injective T)
    (hp : assigned T φ x y p) (hu : assigned T φ u y p) : x = u := by
  have hx := (assigned.degree h hin hp p.natDegree).mpr le_rfl
  have hv := (assigned.degree h hin hu p.natDegree).mpr le_rfl
  apply sub_left_injective (b:=y)
  exact same_code hin φ y hx hv
    ((assigned.unique_level h hp hx).trans (assigned.unique_level h hu hv).symm)

theorem assignment (h : Quasi T) (hin : Function.Injective T)
    (hy : Quasi (add T φ y)) (p : ℂ[X]) :
    (∃! x : H, assigned T φ x y p) ↔ p.eval 0 = 1 ∧ room (add T φ y) p.natDegree := by
  constructor
  · rintro ⟨x,hx,_⟩
    refine ⟨?_,?_⟩
    · simpa only [det_zero,one_mul] using (hx.2 0).symm
    · apply room_of ((assigned.degree h hin hx _).mpr le_rfl)
      intro j hj he
      exact hj.not_ge ((assigned.degree h hin hx j).mp he)
  rintro ⟨h0,hr⟩
  obtain ⟨v,hv,he⟩ := prescribe_poly hin φ y hr p h0 le_rfl
  have hk : atLevel T φ (v+y) y p.natDegree := by rw [atLevel,add_sub_cancel_right]; exact hv
  have hx : assigned T φ (v+y) y p := by
    refine ⟨⟨hy,p.natDegree,hk⟩,?_⟩
    intro z
    rw [atLevel.factor h hy hk z,add_sub_cancel_right,he]
  exact ⟨_,hx,fun _ hu => assigned.unique_vector h hin hu hx⟩

end MathLab.Pole
