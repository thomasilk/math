import MathLab.DelayPair
import MathLab.DelayNormal

/-! The closure of an orbit provides a common invariant subspace. At finite rate every d-th iterate suffices for the d-th powers of all amplitudes. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T F : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {d : ℕ}

def middle (M : Submodule ℂ H) : Prop :=
  M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsClosed (M : Set H)

def stable (T : H →L[ℂ] H) (M : Submodule ℂ H) : Prop := ∀ y ∈ M, T y ∈ M

theorem closed_orbit (hx : x ≠ 0) (hf : φ ≠ 0) (hz : ∀ j : ℕ, φ ((T^j) x) = 0) :
    ∃ M : Submodule ℂ H, middle M ∧ stable T M ∧ x ∈ M ∧ ∀ y ∈ M, φ y = 0 := by
  let V := Submodule.span ℂ (Set.range fun j : ℕ => (T^j) x)
  have he : x ∈ V := Submodule.subset_span ⟨0, by simp⟩
  have hs : MapsTo T (V : Set H) (V : Set H) := by
    intro z h
    change z ∈ V at h
    change T z ∈ V
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact Submodule.subset_span ⟨j+1,by simp only [pow_succ', mul_apply_eq_comp]⟩
    | zero => rw [map_zero]; exact V.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact V.add_mem hy hz
    | smul a y _ hy => rw [map_smul]; exact V.smul_mem a hy
  have hb : V ≤ φ.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hz j
  have hm : V.topologicalClosure ≤ φ.toLinearMap.ker :=
    closure_minimal hb φ.isClosed_ker
  have hv := V.le_topologicalClosure he
  refine ⟨V.topologicalClosure, ⟨V.topologicalClosure.ne_bot_iff.mpr ⟨x,hv,hx⟩, ?_,
    V.isClosed_topologicalClosure⟩, fun _ h => hs.closure T.continuous h, hv, fun _ h => hm h⟩
  intro ht
  apply hf
  ext1 y
  exact hm (ht.symm ▸ (Submodule.mem_top : y ∈ (⊤ : Submodule ℂ H)))

theorem common (hx : x ≠ 0) (hf : φ ≠ 0) (hz : ∀ j : ℕ, φ ((T^j) x) = 0) :
    ∃ M : Submodule ℂ H, middle M ∧ stable T M ∧
      (∀ y, φ.smulRight x y ∈ M) ∧ (∀ y ∈ M, φ.smulRight x y = 0) := by
  obtain ⟨M,hm,ht,he,hu⟩ := closed_orbit hx hf hz
  exact ⟨M,hm,ht, fun y => M.smul_mem (φ y) he, fun y hy => by
    rw [ContinuousLinearMap.smulRight_apply, hu y hy, zero_smul]⟩

variable [CompleteSpace H]

theorem zero_rate (h : lowerRate (T^(d+1)) = 0)
    (hr : Module.rank ℂ (LinearMap.range F.toLinearMap) = 1)
    (hz : ∀ j < d, F*T^j*F = 0) (hp : Quasi (T+F)) :
    ∃ M : Submodule ℂ H, middle M ∧ stable T M ∧
      (∀ y, F y ∈ M) ∧ (∀ y ∈ M, F y = 0) := by
  obtain ⟨x,φ,hx,hf,rfl⟩ := rank_one_representation hr
  have ht := quasi_of_pow (lowerRate.quasi h)
  have hu := all_zero h (fun j hj => (vanish_iff hx hf T j).mp (hz j hj)) hp
  apply common hx hf
  intro n
  have a := signal_jet ht φ x n
  have hg : test T φ x = fun _ => 1 := funext (fun z => by rw [test, hu, sub_zero])
  rw [hg, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero n)] at a
  have hfct : ((n+1).factorial : ℂ) ≠ 0 := by exact_mod_cast (n+1).factorial_ne_zero
  exact neg_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_left hfct)

end MathLab.Delay
