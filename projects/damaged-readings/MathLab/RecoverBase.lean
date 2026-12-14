module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K]

/-!
Finite analogues of conditioning on earlier coefficients in a Fourier array.
The sample positions can be any distinct elements of a field. A report at
a position is an entire linear subspace of possible column values.
-/

abbrev Space (F J : Type) [Field F] := Submodule F (J → F)
abbrev Reports (F J : Type) [Field F] := F → Space F J
abbrev Curve (F J : Type) [Field F] := J → F[X]

def atPoint (y : K) : Curve K I →ₗ[K] (I → K) where
  toFun f i := (f i).eval y
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp [Polynomial.smul_eq_C_mul]

@[simp] theorem atPoint_apply (y : K) (f : Curve K I) (i : I) :
    atPoint y f i = (f i).eval y := rfl

/-- A negative allowance forces the zero polynomial. -/
def within (f : K[X]) (d : ℤ) := f = 0 ∨ (f.natDegree : ℤ) ≤ d

theorem within_iff (f : K[X]) (d : ℤ) :
    within f d ↔ f ∈ degreeLT K (d+1).toNat := by
  by_cases h : f = 0
  · simp [within,h]
  rw [within, or_iff_right h, mem_degreeLT, ← natDegree_lt_iff_degree_lt h]
  omega

theorem within.mono {f : K[X]} {d e : ℤ} (h : within f d) (l : d ≤ e) :
    within f e := h.imp_right (le_trans · l)

theorem within.mul {f g : K[X]} {d e : ℤ} (h : within f d) (k : within g e) :
    within (f*g) (d+e) := by
  rcases h with rfl|h
  · exact Or.inl (zero_mul _)
  rcases k with rfl|k
  · exact Or.inl (mul_zero _)
  exact Or.inr ((Int.ofNat_le.mpr (natDegree_mul_le (p := f) (q := g))).trans
    (by rw [Int.natCast_add]; exact add_le_add h k))

def allowance (F : Type) [Field F] (r : I → ℤ) (d : ℤ) : Submodule F (Curve F I) :=
  Submodule.pi Set.univ fun i => degreeLT F (d+r i+1).toNat

theorem mem_allowance {r : I → ℤ} {d : ℤ} {f : Curve K I} :
    f ∈ allowance K r d ↔ ∀ i, within (f i) (d+r i) := by
  simp [allowance, Submodule.mem_pi, within_iff]

def claims (s : Finset K) (W : Reports K I) :
    Curve K I →ₗ[K] ((x : s) → ((I → K) ⧸ W x)) :=
  LinearMap.pi fun x => (W x).mkQ.comp (atPoint x.val)

def fits (s : Finset K) (W : Reports K I) (r : I → ℤ) (d : ℤ) :=
  allowance K r d ⊓ LinearMap.ker (claims s W)

variable {s : Finset K} {W U : Reports K I} {r : I → ℤ} {d e : ℤ} {y : K}

theorem mem_fits {f : Curve K I} :
    f ∈ fits s W r d ↔
      (∀ i, within (f i) (d+r i)) ∧ ∀ x ∈ s, atPoint x f ∈ W x := by
  rw [fits,Submodule.mem_inf,mem_allowance,LinearMap.mem_ker]
  simp only [funext_iff,claims,LinearMap.pi_apply,LinearMap.comp_apply,Pi.zero_apply,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Subtype.forall]

/-- Solve the bounded polynomial interpolation problem and observe a new fiber. -/
def window (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (d : ℤ) :=
  Submodule.map (atPoint y) (fits s W r d)

theorem mem_window {x : I → K} :
    x ∈ window s W r y d ↔ ∃ f : Curve K I,
      (∀ i, within (f i) (d+r i)) ∧
      (∀ a ∈ s, atPoint a f ∈ W a) ∧ atPoint y f = x := by
  simp only [window, Submodule.mem_map,mem_fits,and_assoc]

theorem mono (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) :
    Monotone (window s W r y) := by
  intro i j h x hx
  obtain ⟨f,hf,hw,he⟩ := mem_window.mp hx
  exact mem_window.mpr ⟨f,fun t => (hf t).mono (by omega),hw,he⟩

theorem mono_reports (h : ∀ x ∈ s, W x ≤ U x) :
    window s W r y d ≤ window s U r y d := by
  intro x hx
  obtain ⟨f,hf,hw,he⟩ := mem_window.mp hx
  exact mem_window.mpr ⟨f,hf,fun a ha => h a ha (hw a ha),he⟩


/-- Every target is allowed, even one of the reported sites. At a reported
site we recover leading directions from curves with a zero there. -/
def fiber (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (d : ℤ) :=
  window s W r y d ⊔ window (s.erase y) W r y (d-1)

theorem fiber_fresh (h : y ∉ s) (W : Reports K I) (r : I → ℤ) (d : ℤ) :
    fiber s W r y d = window s W r y d := by
  rw [fiber,erase_eq_of_notMem h,sup_eq_left]
  exact mono s W r y (by omega)

theorem fiber_mono (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) :
    Monotone (fiber s W r y) :=
  fun _ _ h => sup_le_sup (mono s W r y h) (mono _ W r y (by omega))

theorem fiber_reports (h : ∀ x ∈ s, W x ≤ U x) :
    fiber s W r y d ≤ fiber s U r y d :=
  sup_le_sup (mono_reports h) (mono_reports fun a ha => h a (mem_erase.mp ha).2)

theorem loosen (y : K) :
    window s W r y d ≤ window (s.erase y) W r y d := by
  intro x hx
  obtain ⟨f,hf,hw,he⟩ := mem_window.mp hx
  exact mem_window.mpr ⟨f,hf,fun a ha => hw a (mem_erase.mp ha).2,he⟩

theorem recover_constraints (y : K) (h : y ∈ s) :
    window s W r y d = window (s.erase y) W r y d ⊓ W y := by
  apply le_antisymm
  · refine le_inf (loosen y) ?_
    intro x hx
    obtain ⟨f,_,hw,rfl⟩ := mem_window.mp hx
    exact hw y h
  · rintro x ⟨hx,hz⟩
    obtain ⟨f,hf,hw,rfl⟩ := mem_window.mp hx
    refine mem_window.mpr ⟨f,hf,fun a ha => ?_,rfl⟩
    by_cases he : a = y
    · exact he.symm ▸ hz
    · exact hw a (mem_erase.mpr ⟨he,ha⟩)

theorem overlap (s : Finset K) (W : Reports K I) (r : I → ℤ) (y : K) (d : ℤ) :
    window s W r y d ⊓ window (s.erase y) W r y (d-1) = window s W r y (d-1) := by
  have hh := mono (s.erase y) W r y (show d-1 ≤ d by omega)
  by_cases h : y ∈ s
  · rw [recover_constraints y h, recover_constraints (d := d-1) y h,
      inf_right_comm, inf_eq_right.mpr hh]
  · rw [erase_eq_of_notMem h] at *
    exact inf_eq_right.mpr hh

end MathLab.Recovery

