import MathLab.PoleTail
import MathLab.PoleDual

/-! The padded measurement sees every nonzero vector, possibly after some delay. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

open Delay
set_option maxHeartbeats 650000

def gauge (d k : ℕ) := measureAt (pad d k)

theorem feed_dense (d : ℕ) (v : Dual) (h : ∀ n : ℕ, v ((device d^n) (feed d)) = 0) :
    v = 0 := by
  by_contra hn
  let M := v.toLinearMap.ker
  have ht : M ≠ ⊤ := by
    intro he
    apply hn
    ext x
    exact show x ∈ M from he.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ Seqs))
  have hm : middle M := ⟨M.ne_bot_iff.mpr ⟨feed d,by simpa [M] using h 0,feed_ne d⟩,
    ht,v.isClosed_ker⟩
  exact no_pair d (from_orbit (T:=device d) hm (feed_ne d) h observe)

theorem observable (d k : ℕ) (v : Dual)
    (h : ∀ n : ℕ, gauge d k ((forward d k^n) v) = 0) : v = 0 := by
  have hz : v.comp (adjust d k) = 0 := by
    apply feed_dense d
    intro n
    rw [ContinuousLinearMap.comp_apply,←padded_tail,←forward_power]
    exact h (k+n)
  apply spike_det
  intro i
  have he : v (adjust d k (spike i)) = 0 := DFunLike.congr_fun hz (spike i)
  rw [adjust_spike,map_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (ratioAt_ne d k i)

theorem gauge_moments (d k n : ℕ) :
    gauge d k ((forward d k^n) (point k)) = observe ((device d^n) (feed d)) := by
  rw [gauge,measureAt_apply,forward_power,point_apply,prefix_power,pad_apply,
    ite_eq_right (by omega : ¬ k+n < k),lengthWeight,lengthWeight,Nat.add_sub_cancel_left,
    Nat.sub_self,heights_zero,one_div,device,observe_power]

theorem gauge_ne (d k : ℕ) : gauge d k ≠ 0 := by
  intro h
  have he := gauge_moments d k d
  rw [h,zero_apply,measured_first] at he
  exact zero_ne_one he

end MathLab.Pole
