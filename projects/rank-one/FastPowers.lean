/-
The packaging of levels as a Tower adapts parts of
anthropics/formal-math/isp-hilbert-spaces/Minimal/Construction.lean,
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0, see LICENSE-Anthropic.
SPDX-License-Identifier: Apache-2.0

Changes in this file: impose a new tolerance before each link is
chosen. Keep a bound on the next step for the monomial killed by
the current level. Obtain an arbitrary subsequence decay theorem.
-/
import Minimal.Main
import MathLab.Orbit
import MathLab.Decay

/-!
One can prescribe arbitrary smallness at infinitely many powers of
the operator. The exponents are selected by the construction.
This changes the tower and retains the original limiting argument.
The complex case of C. Badea, arXiv:2612.11974v1, Theorem A(d),
already yields this smallness at selected powers. Here we give a
Lean derivation of the special case using the original tower.
-/
open Polynomial Module Filter Topology IspMinimal
noncomputable section
namespace MathLab.Fast

/-- Feed the step constructor a smaller incoming tolerance. Its output
still satisfies all the original link conditions. -/
theorem short_step (a : Level) (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ b : Level, Nonempty (Link n a b) ∧
        2 * (ell (X ^ a.q) * b.τ) ≤ δ := by
  let c := ell (X ^ a.q)
  have hc : 0 ≤ c := ell_nonneg _
  let u := min a.τ (δ / (c + 1))
  have hu : 0 < u := lt_min a.τ_pos (by positivity)
  have hut : u ≤ a.τ := min_le_left _ _
  let a' : Level := { a with
    τ := u
    τ_pos := hu
    norm_T := (add_le_add_right hut _).trans a.norm_T }
  obtain ⟨b, l⟩ := Classical.choice (a'.exists_next n)
  have hτ : b.τ ≤ u / 2 := l.τ_half
  have ht := le_trans (show 2*b.τ ≤ u by linarith) (min_le_right a.τ (δ / (c + 1)))
  have he := (le_div_iff₀ (show 0 < c+1 by positivity)).mp ht
  refine ⟨b, ⟨⟨l.V, l.Vm, l.Vp, ?_, l.γ_le, l.μmin_eq, l.inter, l.aeval_le, l.Vm_V,
    l.Vp_V, l.pyth, l.reach, l.split, l.rank_lt⟩⟩, ?_⟩
  · linarith
  · change 2 * (c * b.τ) ≤ δ
    linarith [b.τ_pos]

variable (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
include hε in
theorem next (a : Level) (n : ℕ) :
    ∃ b : Level, Nonempty (Link n a b) ∧ 2 * (ell (X ^ a.q) * b.τ) ≤
      min (ε a.q) ((1 / ((n : ℝ) + 1)) ^ a.q) :=
  short_step a n (lt_min (hε _) (by positivity))

def stage (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) : ℕ → Level
  | 0 => baseLevel
  | n+1 => (next ε hε (stage ε hε n) n).choose

def link (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (n : ℕ) :
    Link n (stage ε hε n) (stage ε hε (n+1)) :=
  Classical.choice (next ε hε (stage ε hε n) n).choose_spec.1

theorem threshold (n : ℕ) :
    ∀ k ≤ n, (stage ε hε n).μmin ≤ (stage ε hε k).μ := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact (stage ε hε 0).μmin_le
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with h | rfl
    · rw [(link ε hε n).μmin_eq]
      exact (min_le_left _ _).trans (ih k (Nat.lt_succ_iff.mp h))
    · exact (stage ε hε (n+1)).μmin_le

/-- Assemble the levels with the extra tolerances. -/
def system (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) : Tower where
  K n := (stage ε hε n).K
  T n := (stage ε hε n).T
  V n := (link ε hε n).V
  Vm n := (link ε hε n).Vm
  Vp n := (link ε hε n).Vp
  τ n := (stage ε hε n).τ
  μ n := (stage ε hε n).μ
  τ_pos n := (stage ε hε n).τ_pos
  μ_pos n := (stage ε hε n).μ_pos
  τ_zero := rfl
  μ_zero := rfl
  τ_half n := (link ε hε n).τ_half
  γ_le n k hk := (link ε hε n).γ_le.trans
    (mul_le_mul_of_nonneg_left (threshold ε hε n k hk) (by positivity))
  norm_T n := by
    linarith [(stage ε hε n).norm_T, (link ε hε n).τ_half, (stage ε hε (n+1)).τ_pos]
  inter n := (link ε hε n).inter
  aeval_le n := (link ε hε n).aeval_le
  Vm_V n := (link ε hε n).Vm_V
  Vp_V n := (link ε hε n).Vp_V
  pyth n := (link ε hε n).pyth
  reach n := (link ε hε n).reach
  split n := (link ε hε n).split
  rank_lt n := (link ε hε n).rank_lt

include hε in
/-- For *each* prescribed positive function there exists a corresponding
operator, with small powers at an increasing sequence of times. -/
theorem exists_fast :
    ∃ T : ℓ2 →L[ℂ] ℓ2, NoMiddle T ∧ ‖T‖ ≤ 1 ∧
      Tendsto (fun m : ℕ => ‖T ^ m‖ ^ (1 / (m : ℝ))) atTop (𝓝 0) ∧
      ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ n, 0 < q n ∧ ‖T ^ (q n)‖ ≤ ε (q n) := by
  let t := system ε hε
  obtain ⟨J, hJ⟩ := exists_embed t.K t.V t.rank_lt
  obtain ⟨T, hT⟩ := t.exists_limit J hJ
  let q := fun n => (stage ε hε n).q
  have hq : StrictMono q := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (stage ε hε n).q < (stage ε hε (n+1)).q
    rw [← (stage ε hε n).block.finrank_eq, ← (stage ε hε (n+1)).block.finrank_eq]
    exact t.rank_lt n
  have hp (n) : 0 < q n := (stage ε hε n).one_le_q
  have hb (n : ℕ) : ‖T ^ (q n)‖ ≤ min (ε (q n)) ((1 / ((n : ℝ) + 1)) ^ q n) := by
    have e : (t.T n) ^ (q n) = 0 := (stage ε hε n).block.pow_eq_zero
    have h := hT.aeval_norm n (X ^ q n)
    rw [map_pow, aeval_X, map_pow, aeval_X, e, norm_zero, zero_add] at h
    exact h.trans (next ε hε (stage ε hε n) n).choose_spec.2
  exact ⟨T, fun M => t.no_invariant_subspace J hJ T hT M, hT.norm_le,
    fast_root_limit T q hq hp (fun n => (le_min_iff.mp (hb n)).2),
    q, hq, fun n => ⟨hp n, (le_min_iff.mp (hb n)).1⟩⟩

#print axioms exists_fast
end MathLab.Fast
