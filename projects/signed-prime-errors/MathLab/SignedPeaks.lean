import MathLab.SignedBlock
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Limit points from signed waves. The hypotheses permit any absolutely
summable real coefficients, with no restriction on the frequencies.
-/
noncomputable section
namespace MathLab.Sampling
open Real Filter Topology

def InBlocks (P : ℕ → Prop) : Prop :=
  ∃ L : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n ≤ N + L ∧ P n

theorem InBlocks.imp {P Q : ℕ → Prop} (h : InBlocks P) (h' : ∀ n, P n → Q n) :
    InBlocks Q := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, fun N => ?_⟩
  obtain ⟨n, hn, hn', hn''⟩ := hL N
  exact ⟨n, hn, hn', h' n hn''⟩

variable {F : ℝ → ℝ} {c g : ℕ → ℝ} {b : ℝ}

theorem signed_blocks (hc : Summable (fun i => |c i|))
    (hF : Tendsto (fun x => F x - oscillation g c x) atTop (𝓝 0)) (hb : 1 < b)
    (k : ℕ) {U : Set ℝ} (hU : U ∈ 𝓝 (oscillation g c (b ^ k))) :
    InBlocks (fun n => F (b ^ n) ∈ U) := by
  by_contra h
  unfold InBlocks at h
  push Not at h
  choose N hN using h
  obtain ⟨j, v, hv, hj, hz⟩ := block_return g b k N
  have he := signed_return hc hz
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hb).comp hv
  have hh : Tendsto (fun n => F (b ^ v n)) atTop (𝓝 (oscillation g c (b ^ k))) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using (hF.comp ht).add he
  obtain ⟨n, ⟨hn₁, hn₂⟩, hn⟩ := (hj.and (hh.eventually hU)).exists
  exact hN (j n) (v n) hn₁ hn₂ hn

theorem grid_meets {l u : ℝ} (hl : 1 ≤ l) (hu : l^2 ≤ u)
    (hb : 1 < b) (hbu : b ≤ u) : ∃ k : ℕ, l ≤ b ^ k ∧ b ^ k ≤ u := by
  rcases le_total l b with h | h
  · exact ⟨1, by simpa, by simpa⟩
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near hl hb
  refine ⟨n+1, hn₂.le, ?_⟩
  rw [pow_succ]
  refine le_trans ?_ hu
  rw [sq]
  exact mul_le_mul hn₁ h (by linarith) (by linarith)

theorem signs_in_blocks (hc : Summable (fun i => |c i|))
    (hF : Tendsto (fun x => F x - oscillation g c x) atTop (𝓝 0))
    {l u A B : ℝ} (hl : 1 ≤ l) (hu : l^2 ≤ u)
    (hlow : oscillation g c 1 < A)
    (hhigh : ∀ x : ℝ, l ≤ x → x ≤ u → B < oscillation g c x)
    (hb : 1 < b) (hbu : b ≤ u) :
    InBlocks (fun n => F (b ^ n) < A) ∧ InBlocks (fun n => B < F (b ^ n)) := by
  obtain ⟨k, hk, hk'⟩ := grid_meets hl hu hb hbu
  constructor
  · exact signed_blocks hc hF hb 0 (gt_mem_nhds (by simpa using hlow))
  · exact signed_blocks hc hF hb k (lt_mem_nhds (hhigh _ hk hk'))

end MathLab.Sampling
