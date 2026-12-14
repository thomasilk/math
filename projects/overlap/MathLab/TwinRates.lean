module

public import MathLab.DepthUnion
public import MathLab.FieldHeights

@[expose] public section
noncomputable section
namespace MathLab.Towers
open Module ExpCycle ClosedTuples ElPaths
open Complex (exp exp_add exp_sub exp_ne_zero exp_zero)
open scoped Classical
variable {I J : Type} {M N : Submodule ℚ ℂ} {K L : IntermediateField ℚ ℂ}
  {x y : ℂ} {u : I → ℂ} {v : J → ℂ}


/-- A derivation hitting a prescribed discrepancy on the base must kill
the base when that prescription vanishes on its input space. -/
theorem choose_delta (r : Rigid M K) (hd : Discrepancy) (f : ℂ →+ ℂ)
    (hf : ∀ x ∈ M, f x = 0) :
    ∃ d : Delta, (∀ x ∈ K, d x = 0) ∧ ∀ x, d x - rate d x = f x := by
  obtain ⟨d,h⟩ := hd f
  exact ⟨d,r.kill d (fun x hx => (h x).trans (hf x hx)),h⟩

/-- Agreement of discrepancies on the inputs implies agreement on
every number in the field. -/
theorem agree (r : Rigid M K) (d e : Delta)
    (he : ∀ z ∈ M, d z - rate d z = e z - rate e z) :
    ∀ z ∈ K, d z = e z := by
  have h : ∀ z ∈ M, (d-e) z - (d-e) (exp z) / exp z = 0 := by
    intro z hz
    change d z - e z - (d (exp z) - e (exp z)) / exp z = 0
    rw [sub_div,sub_sub_sub_comm]
    exact sub_eq_zero.mpr (he z hz)
  exact fun z hz => sub_eq_zero.mp (r.kill (d-e) h _ hz)

/-- Prescribe the logarithmic derivatives of *every* exponential up
through height n. Each new choice of discrepancy corrects one further
level and leaves the preceding derivatives unchanged. -/
theorem upward (r : Rigid M K) (hd : Discrepancy) (g : ℂ →+ ℂ)
    (hg : ∀ z ∈ M, g z = 0) (n : ℕ) :
    ∃ d : Delta, (∀ z ∈ K, d z = 0) ∧ ∀ z ∈ height K n, rate d z = g z := by
  induction n with
  | zero =>
    obtain ⟨d,hk,h⟩ := choose_delta r hd (-g) (fun z hz => by simp [hg z hz])
    refine ⟨d,hk,fun z hz => ?_⟩
    have hh := h z
    rw [hk z hz,zero_sub,AddMonoidHom.neg_apply,neg_inj] at hh
    exact hh
  | succ n ih =>
    obtain ⟨e,he,hu⟩ := ih
    obtain ⟨d,hk,h⟩ := choose_delta r hd (e.toLinearMap.toAddMonoidHom - g) (by
      intro z hz
      exact sub_eq_zero.mpr ((he z (r.inside hz)).trans (hg _ hz).symm))
    have ha := agree (r.next n) d e (fun z hz => by
      rw [h,hu z hz]
      rfl)
    refine ⟨d,hk,fun z hz => ?_⟩
    have h' : d z - rate d z = e z - g z := h z
    rw [ha z hz,sub_right_inj] at h'
    exact h'

/-- An input from any height whose exponential lies back in the base
was already in the original input space. -/
theorem descend (r : Rigid M K) (hd : Discrepancy)
    {n : ℕ} (hx : x ∈ height K n) (he : exp x ∈ K) : x ∈ M := by
  induction n with
  | zero => exact (r.domain hd _).mpr ⟨hx,he⟩
  | succ n ih =>
    exact ih (((r.next n).domain hd _).mpr
      ⟨hx,height_mono K (Nat.zero_le (n+1)) he⟩)

end MathLab.Towers

