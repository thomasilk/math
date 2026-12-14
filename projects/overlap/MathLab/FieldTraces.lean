module

public import MathLab.FieldGround
public import MathLab.FieldLinear

@[expose] public section

noncomputable section
namespace MathLab.ClosedTuples
open Complex Module ExpCycle


/-- The measured values of a derivation on the inputs. -/
def velocities (s : Set ℂ) : fixed →ₗ[ℂ] s → ℂ where
  toFun d x := d.val x.val
  map_add' _ _ := by ext x : 1; rfl
  map_smul' _ _ := by ext x : 1; rfl

/-- The same measurement corrected by the velocities of the outputs. -/
def differences (s : Set ℂ) : fixed →ₗ[ℂ] s → ℂ where
  toFun d x := d.val x.val - d.val (exp x.val) / exp x.val
  map_add' d e := by
    funext x
    change d.val _ + e.val _ - (d.val _ + e.val _) / _ = (_ - _) + (_ - _)
    rw [add_div, add_sub_add_comm]
  map_smul' a d := by
    funext x
    change a * d.val _ - (a * d.val _) / _ = a * (_ - _)
    rw [mul_sub, mul_div_assoc]

variable {s : Set ℂ} (hs : Closed s) (hd : Discrepancy)
include hs hd

/-- The central finite rank argument. Discrepancies depend only on velocities.
Conversely every velocity pattern can be requested as a discrepancy. -/
theorem Closed.equal :
    (velocities s).range = (differences s).range ∧
    (velocities s).ker = (differences s).ker := by
  let _ : Finite s := hs.finite
  apply equal_readings
  · intro d ha
    have hu : ∀ a ∈ s, d.val a = 0 := fun a h =>
      congrFun (LinearMap.mem_ker.mp ha) ⟨a,h⟩
    apply LinearMap.mem_ker.mpr
    funext x
    change d.val x.val - d.val (exp x.val) / exp x.val = 0
    rw [hu x x.property, through_base d hu (hs.output _ x.property), zero_div, sub_self]
  · rintro _ ⟨d,rfl⟩
    obtain ⟨e,he⟩ := relative hd d.val.toLinearMap (fun _ hx => fixed_apply d hx)
    exact ⟨e, funext fun i => he i.val⟩

/-- Move a closed tuple with any additive pattern fixing the elementary field. -/
theorem Closed.match_values (f : ℂ →ₗ[ℚ] ℂ) (hf : ∀ a ∈ Liouvillian, f a = 0) :
    ∃ d : fixed, ∀ a ∈ s, d.val a = f a := by
  obtain ⟨e,he⟩ := relative hd f hf
  have hh : (fun a : s => f a.val) ∈ (velocities s).range := by
    rw [(hs.equal hd).1]
    exact ⟨e, funext fun a => he a.val⟩
  obtain ⟨d,hd'⟩ := hh
  exact ⟨d, fun a ha => congrFun hd' ⟨a,ha⟩⟩

/-- A derivation with zero discrepancy on a closed tuple kills the tuple. -/
theorem Closed.lock (d : fixed) (h : ∀ a ∈ s, d.val a - d.val (exp a) / exp a = 0) :
    ∀ a ∈ s, d.val a = 0 := by
  have hh : d ∈ (velocities s).ker := by
    rw [(hs.equal hd).2]
    exact LinearMap.mem_ker.mpr (funext fun a => h _ a.property)
  exact fun a ha => congrFun (LinearMap.mem_ker.mp hh) ⟨a,ha⟩

end MathLab.ClosedTuples

