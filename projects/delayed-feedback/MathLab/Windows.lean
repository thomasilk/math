import MathLab.Orbit
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Scalar observations of an operator with no nontrivial closed invariant subspace.
Any consecutive finite block can be synthesized by finitely many linear combinations
of arbitrarily late blocks of the same length. In particular no nonzero linear
recurrence can hold, even eventually.
-/
noncomputable section
namespace MathLab
open Submodule
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T : H →L[ℂ] H} {x : H} {φ : H →L[ℂ] ℂ}

/-- Each nonzero vector is seen by a nonzero continuous linear functional after some step. -/
theorem NoMiddle.detect (hT : NoMiddle T) (hx : x ≠ 0) (hφ : φ ≠ 0) :
    ∃ k : ℕ, φ ((T ^ k) x) ≠ 0 := by
  by_contra! h
  have hs : span ℂ (Set.range fun n : ℕ => (T ^ n) x) ≤ φ.toLinearMap.ker := by
    apply span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact h n
  apply hφ
  ext1 y
  exact closure_minimal hs φ.isClosed_ker (hT.cyclic hx y)

theorem NoMiddle.no_return (hT : NoMiddle T) (inf : ¬FiniteDimensional ℂ H)
    (hx : x ≠ 0) (n : ℕ) :
    (T ^ n) x ∉ span ℂ (Set.range fun i : Fin n => (T ^ i.val) x) := by
  intro hn
  let v : Fin n → H := fun i => (T ^ i.val) x
  let M := span ℂ (Set.range v)
  have he (k : ℕ) (hk : k ≤ n) : (T ^ k) x ∈ M := by
    rcases hk.eq_or_lt with rfl | hl
    · exact hn
    · exact subset_span ⟨⟨k, hl⟩, rfl⟩
  have hxM : x ∈ M := by simpa using he 0 (Nat.zero_le n)
  have hmap : M.map T.toLinearMap ≤ M := by
    apply (map_span_le T.toLinearMap (Set.range v) M).mpr
    rintro _ ⟨i, rfl⟩
    have := he (i.val + 1) i.isLt
    rw [pow_succ', mul_apply_eq_comp] at this
    exact this
  have : FiniteDimensional ℂ M := Module.Finite.span_of_finite ℂ (Set.finite_range v)
  rcases hT M M.closed_of_finiteDimensional (fun _ hy => hmap ⟨_, hy, rfl⟩) with hb | ht
  · exact hx ((M.eq_bot_iff.mp hb) _ hxM)
  · apply inf
    exact FiniteDimensional.of_surjective M.subtype fun y =>
      ⟨⟨y, by rw [ht]; exact mem_top⟩, rfl⟩

theorem NoMiddle.free_iterates (hT : NoMiddle T) (inf : ¬FiniteDimensional ℂ H)
    (hx : x ≠ 0) (m : ℕ) :
    LinearIndependent ℂ (fun i : Fin m => (T ^ i.val) x) := by
  induction m with
  | zero => exact linearIndependent_empty_type
  | succ m ih => exact linearIndependent_finSucc'.mpr ⟨ih, hT.no_return inf hx m⟩

theorem NoMiddle.no_recurrence (hT : NoMiddle T) (inf : ¬FiniteDimensional ℂ H)
    (hx : x ≠ 0) (hφ : φ ≠ 0) {m : ℕ} (N : ℕ) (c : Fin m → ℂ)
    (h : ∀ k : ℕ, ∑ i, c i * φ ((T ^ (N+k+i.val)) x) = 0) :
    ∀ i, c i = 0 := by
  have hx' (j : ℕ) : (T ^ j) x ≠ 0 := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      simpa using hT.no_eigenvector inf ih 0
  apply (Fintype.linearIndependent_iff.mp (hT.free_iterates inf (hx' N) m)) c
  by_contra hn
  obtain ⟨k, hk⟩ := hT.detect hn hφ
  apply hk
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Eq.trans ?_ (h k)
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add,
    show k + i.val + N = N + k + i.val by omega]

/-- Every m-vector is a finite linear combination of observed length-m
blocks. The starting times of all those blocks may exceed any given delay. -/
theorem NoMiddle.all_windows (hT : NoMiddle T) (inf : ¬FiniteDimensional ℂ H)
    (hx : x ≠ 0) (hφ : φ ≠ 0) (N m : ℕ) :
    span ℂ (Set.range (fun (k : ℕ) (i : Fin m) => φ ((T ^ (N+k+i.val)) x))) = ⊤ := by
  let v := fun (k : ℕ) (i : Fin m) => φ ((T ^ (N+k+i.val)) x)
  let M := span ℂ (Set.range v)
  by_contra h
  obtain ⟨f, hf, hz⟩ := M.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  let e := Pi.basisFun ℂ (Fin m)
  have expand (y : Fin m → ℂ) : f y = ∑ i, f (e i) * y i := by
    calc
      f y = f (∑ i, (e.repr y) i • e i) := congrArg f (e.sum_repr y).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, e, Pi.basisFun_repr, mul_comm]
  have hc : ∀ i, f (e i) = 0 := by
    apply hT.no_recurrence inf hx hφ N
    intro k
    exact (expand (v k)).symm.trans (hz (subset_span ⟨k, rfl⟩))
  exact hf (LinearMap.ext fun y => by rw [expand]; simp [hc])

end MathLab
