import MathLab.PoleTrace
import MathLab.DelayCommon

/-! Subtract the finite list from the response. A short sequence of coefficient identities turns into a delay for a perturbation with spectral radius zero. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def diff (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x : H) (p : ℂ[X]) (k : ℕ) :=
  φ ((T^k) x) + p.coeff (k+1)

theorem agree (h : ∀ j < k, φ ((T^j) y) = 0) (v : H) :
    φ (((add T φ y)^k) v) = φ ((T^k) v) := by
  induction k generalizing v with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ,pow_succ T,mul_apply_eq_comp,mul_apply_eq_comp,ih (fun j hj => h j (by omega)),
      feedback,map_add,map_smul,map_add,map_smul,h k (Nat.lt_succ_self _),smul_zero,add_zero]

variable [CompleteSpace H] {p : ℂ[X]} {L : Multiset ℂ}

theorem difference (h : Quasi T) (hp : assigned T φ x y p)
    (hz : ∀ j < k, φ ((T^j) y) = 0) : φ ((T^k) y) = diff T φ x p k := by
  have h0 : p.eval 0 = 1 := by simpa only [det_zero,one_mul] using (hp.2 0).symm
  have he := (coefficients h hp.1 p h0).mp hp k
  rw [agree hz,map_sub,map_sub] at he
  unfold diff
  linear_combination -he

theorem delay_from (h : Quasi T) (hp : assigned T φ x y p)
    (hf : ∀ j < k, diff T φ x p j = 0) : ∀ j < k, φ ((T^j) y) = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [difference h hp (fun i hi => ih i hi (hi.trans hj)),hf j hj]

theorem deflated (h : lowerRate (T^(k+1)) ≠ ⊤)
    (hL : (0:ℂ) ∉ L) (hl : realizes (add T φ x) L)
    (hf : ∀ j < k, diff T φ x (index L) j = 0) :
    (∀ z : ℂ, det T φ x z = (index L).eval z *
      exp (-diff T φ x (index L) k * z^(k+1))) ∧
    Real.exp 1 * ‖diff T φ x (index L) k‖ ≤ (lowerRate (T^(k+1))).toReal := by
  have ht := Delay.quasi_of_pow (lowerRate.finite_quasi h)
  have he := (finite_list ht φ x).mpr ⟨L,hL,hl⟩
  obtain ⟨y,hy⟩ := finite_center ht φ x ((finite_spectrum ht φ x).mp he)
  have hp := (index_iff ht hL).mpr ⟨hy,hl⟩
  have hz := delay_from ht hp hf
  obtain ⟨hu,hb⟩ := Delay.normal h hz hy.1
  rw [← difference ht hp hz]
  exact ⟨fun z => by rw [hp.2,det,hu,sub_sub_cancel,mul_comm],hb⟩

theorem shared (h : lowerRate (T^(k+1)) = 0)
    (hin : Function.Injective T) (hx : x ≠ 0) (hf : φ ≠ 0)
    (hL : (0:ℂ) ∉ L) (hl : realizes (add T φ x) L)
    (he : ∀ j < k, diff T φ x (index L) j = 0) :
    ∃ M : Submodule ℂ H, Delay.middle M ∧ (∀ v ∈ M, φ v = 0) ∧
      ∀ u : H, Delay.stable (add T φ u) M := by
  have ht := Delay.quasi_of_pow (lowerRate.quasi h)
  have hu := (finite_list ht φ x).mpr ⟨L,hL,hl⟩
  obtain ⟨y,hy⟩ := finite_center ht φ x ((finite_spectrum ht φ x).mp hu)
  have hz := delay_from ht ((index_iff ht hL).mpr ⟨hy,hl⟩) he
  have hn := nonzero_center hin hx hy
  obtain ⟨M,hm,hs,_,hb⟩ := Delay.zero_rate h (Delay.rank_one hn hf)
    (fun j hj => (Delay.vanish_iff hn hf T j).mpr (hz j hj)) hy.1
  have hφ (v : H) (hv : v ∈ M) : φ v = 0 :=
    (smul_eq_zero.mp (show φ v • y = 0 from hb v hv)).resolve_right hn
  refine ⟨M,hm,hφ,fun u v hv => ?_⟩
  rw [feedback,hφ v hv,zero_smul,add_zero]
  exact hs v hv

theorem trace_detects (h : lowerRate (T^2) = 0)
    (hin : Function.Injective T) (hx : x ≠ 0) (hf : φ ≠ 0)
    (hL : (0:ℂ) ∉ L) (hl : realizes (add T φ x) L) (he : φ x = L.sum) :
    ∃ M : Submodule ℂ H, Delay.middle M ∧ (∀ v ∈ M, φ v = 0) ∧
      ∀ u : H, Delay.stable (add T φ u) M := by
  apply shared (k:=1) h hin hx hf hL hl
  intro j hj
  rw [diff,Nat.lt_one_iff.mp hj,pow_zero,one_apply_eq_self,he,zero_add,index_one,add_neg_cancel]

end MathLab.Pole
