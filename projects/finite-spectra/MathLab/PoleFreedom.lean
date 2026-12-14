import MathLab.PoleOutput

/-! The ambiguity left by any finite list, within one family, is the same linear subspace. This subspace depends only on the unperturbed operator and the measurement. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def hidden (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) : Submodule ℂ H where
  carrier := {u | ends S u ∧ ∀ j : ℕ, φ ((S^j) u) = 0}
  zero_mem' := ⟨ends_zero _,fun _ => by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨hu.add hv,fun j => by rw [map_add,map_add,hu',hv',zero_add]⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨hu.smul c,fun j => by rw [map_smul,map_smul,hu',smul_zero]⟩

theorem mem_hidden : v ∈ hidden S φ ↔ ends S v ∧ ∀ j : ℕ, φ ((S^j) v) = 0 := Iff.rfl

theorem hidden_add (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) :
    hidden (add T φ x) φ = hidden T φ := by
  ext v
  rw [mem_hidden,mem_hidden]
  constructor
  · rintro ⟨⟨k,hk⟩,he⟩
    have hh (j : ℕ) : (T^j) v = ((add T φ x)^j) v := by
      induction j with
      | zero => rw [pow_zero,pow_zero,one_apply_eq_self]
      | succ j ih =>
        rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,feedback,
          he,zero_smul,add_zero]
    exact ⟨⟨k,(hh k).trans hk⟩,fun i => (congrArg φ (hh i)).trans (he i)⟩
  rintro ⟨⟨k,hk⟩,he⟩
  have hh (j : ℕ) : ((add T φ x)^j) v = (T^j) v := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self]
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,feedback,
        he,zero_smul,add_zero]
  exact ⟨⟨k,(hh k).trans hk⟩,fun i => (congrArg φ (hh i)).trans (he i)⟩

variable [CompleteSpace H] {p : ℂ[X]} {L : Multiset ℂ}

theorem freedom (h : Quasi T) (hp : assigned T φ x y p) (v : H) :
    assigned T φ v y p ↔ v-x ∈ hidden T φ := by
  have h0 : p.eval 0 = 1 := by simpa only [det_zero,one_mul] using (hp.2 0).symm
  have he := (coefficients h hp.1 p h0).mp hp
  rw [← hidden_add T φ y,mem_hidden]
  constructor
  · intro hv
    have hd := (coefficients h hv.1 p h0).mp hv
    have hx : ends (add T φ y) (x-y) := hp.1.2
    have hu : ends (add T φ y) (v-y) := hv.1.2
    rw [show v-x = (v-y)-(x-y) by abel]
    exact ⟨hu.sub hx,fun j => by rw [map_sub,map_sub,he,hd,sub_self]⟩
  rintro ⟨hu,hd⟩
  have hx : ends (add T φ y) (x-y) := hp.1.2
  have hv : over T φ v y := ⟨hp.1.1,by
    change ends (add T φ y) (v-y)
    rw [show v-y = (v-x)+(x-y) by abel]
    exact hu.add hx⟩
  apply (coefficients h hv p h0).mpr
  intro j
  rw [show v-y = (v-x)+(x-y) by abel,map_add,map_add,hd,he,zero_add]

theorem same_list (h : Quasi T) (hL : (0:ℂ) ∉ L)
    (hx : realizes (add T φ x) L) (v : H) :
    (related T φ x v ∧ realizes (add T φ v) L) ↔ v-x ∈ hidden T φ := by
  have hf := (finite_list h φ x).mpr ⟨L,hL,hx⟩
  obtain ⟨y,hy⟩ := finite_center h φ x ((finite_spectrum h φ x).mp hf)
  rw [same_family hy,← index_iff h hL]
  exact freedom h ((index_iff h hL).mpr ⟨hy,hx⟩) v

end MathLab.Pole
