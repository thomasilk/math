module

public import MathLab.RecoverErrors

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {U V : Space K I}
  {r : I → ℤ} {u v d : ℤ} {y : K}

/-- A space has witnesses of cost at most d. It is enough to supply them
for generators, by the linearity proved in 'supported_iff'. -/
def supported (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K)
    (d : ℤ) (V : Space K I) : Prop :=
  V ≤ Submodule.span K (offered s W r y d)

omit [Fintype I] in
theorem supported_iff : supported s W r y d V ↔ V ≤ fiber s W r y d := by
  rw [supported,all_answers]

omit [Fintype I] in
theorem supported_span (G : Set (I → K)) (hg : V ≤ Submodule.span K G)
    (p : ∀ x ∈ G, ∃ f : Curve K I, affordable s W r d f ∧ atPoint y f = x) :
    supported s W r y d V :=
  hg.trans (Submodule.span_mono p)

/-- A proposed fiber comes with both witnesses and checks. -/
def explains (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K)
    (V : Space K I) : Prop :=
  ∃ u v : ℤ, u + v < s.card ∧ supported s W r y u V ∧
    supported s (tests W) (-r) y v (perp V)

/-- Recovery works at every cut between the two price bounds. -/
theorem plateau (ha : supported s W r y u V)
    (hb : supported s (tests W) (-r) y v (perp V))
    (hu : u ≤ d) (hv : d + v < s.card) : fiber s W r y d = V := by
  rw [supported_iff] at ha hb
  apply le_antisymm
  · have hx : perp V ≤ perp (fiber s W r y d) := hb.trans (fiber_sound hv)
    simpa only [perp_perp] using perp_anti hx
  · exact ha.trans (fiber_mono s W r y hu)

/-- Characterization. The resulting flag gives all explanations, with no
promise that a low-cost model existed in advance. -/
theorem classification :
    explains s W r y V ↔ ∃ d : ℤ, fiber s W r y d = V := by
  constructor
  · rintro ⟨u,v,he,ha,hb⟩
    exact ⟨u,plateau ha hb le_rfl he⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d,(s.card:ℤ)-1-d,by omega,supported_iff.mpr le_rfl,
      supported_iff.mpr (dual s y W r d).ge⟩

theorem nested (ha : explains s W r y U) (hb : explains s W r y V) :
    U ≤ V ∨ V ≤ U := by
  obtain ⟨u,rfl⟩ := classification.mp ha
  obtain ⟨v,rfl⟩ := classification.mp hb
  exact (le_total u v).imp (fun e => fiber_mono s W r y e) (fun e => fiber_mono s W r y e)

/-- Only the dimension of the intended answer must be supplied, with no
choice of cost split and no list of bad measurements. -/
theorem unique (ha : explains s W r y U) (hb : explains s W r y V)
    (he : finrank K U = finrank K V) : U = V := by
  rcases nested ha hb with g|g
  · exact Submodule.eq_of_le_of_finrank_eq g he
  · exact (Submodule.eq_of_le_of_finrank_eq g he.symm).symm

theorem decode (ha : explains s W r y V)
    (he : finrank K (fiber s W r y d) = finrank K V) :
    fiber s W r y d = V :=
  unique (classification.mpr ⟨d,rfl⟩) ha he

end MathLab.Recovery


