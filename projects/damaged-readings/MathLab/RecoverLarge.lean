module

public import MathLab.RecoverJump

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

namespace Motion

variable (A : Motion K I) {s : Finset K} {W : Reports K I} {r : I → ℤ} {a : K} {d e : ℤ}

/-- With enough degrees, assign a value of the motion independently at
one site. Multiply by the locator of all the other sites. -/
theorem one_value (s : Finset K) (W : Reports K I) (r : I → ℤ) (a : K)
    (he : (A.full r a).choose + s.card ≤ e) :
    A.plane a ≤ A.read (s.erase a) W r a e := by
  intro x hx
  rw [← (A.full r a).choose_spec] at hx
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨hc,hv⟩ := A.mem_parts.mp hf
  let p := locator (s.erase a)
  have hp : p.eval a ≠ 0 := locator_ne (notMem_erase a s)
  have hn : p ≠ 0 := fun h => hp (by rw [h,eval_zero])
  refine ((A.read _ _ _ _ _).smul_mem_iff hp).mp ?_
  refine ⟨fun i => p * f i,⟨mem_fits.mpr ⟨?_,?_⟩,(A.cancel p hn f).mpr hv⟩,scale _ _ _⟩
  · intro i
    have hb := card_le_card (erase_subset a s)
    exact ((locator_bound _).mul (hc i)).mono (by omega)
  · intro z hz
    rw [scale,show p.eval z = 0 from locator_zero hz,zero_smul]
    exact (W z).zero_mem

theorem large (s : Finset K) (W : Reports K I) (r : I → ℤ) :
    ∃ b : ℤ, ∀ e : ℤ, b ≤ e → A.price s W r =
      (A.rank:ℤ) * (e+1) - finrank K (A.joint s W r e) := by
  let w (x : K) := (A.full r x).choose.toNat
  let b := (insert 0 s).sup w
  refine ⟨(b:ℤ)+s.card,fun e he => ?_⟩
  have hb (a : K) (ha : a ∈ insert 0 s) : (A.full r a).choose + s.card ≤ e := by
    have hh : (A.full r a).choose.toNat ≤ b := le_sup (f := w) ha
    omega
  have hz := hb 0 (mem_insert_self _ _)
  have hc := A.full_charge (s := s) (W := W) (d := e) (r := r)
    (fun a ha => A.one_value s W r a (hb a (mem_insert_of_mem ha)))
  rw [price,A.at_height (A.stays (A.full r 0).choose_spec (show _ ≤ e by omega)),deficit]
  omega

end Motion

end MathLab.Recovery

