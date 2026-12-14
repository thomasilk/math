import MathLab.PoleReadings
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A rank-one change of an injection can add at most one dimension per power. A plateau is permanent. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def null (S : H →L[ℂ] H) (n : ℕ) : Submodule ℂ H :=
  LinearMap.ker (S^n).toLinearMap

theorem mem_null : v ∈ null S n ↔ (S^n) v = 0 := Iff.rfl

theorem null_mono (S : H →L[ℂ] H) (hn : k ≤ n) : null S k ≤ null S n :=
  fun _ hv => lift_kill hv hn

theorem room_succ : room S (k+1) ↔ ∃ u : H, (S^(k+1)) u = 0 ∧ (S^k) u ≠ 0 := by
  constructor
  · exact fun h => h _ (Nat.lt_succ_self _)
  rintro ⟨u,hu,hn⟩
  apply room_of hu
  intro j hj he
  exact hn (lift_kill he (Nat.le_of_lt_succ hj))

theorem plateau (hn : ¬ room S (k+1)) (n : ℕ) : null S n ≤ null S k := by
  rw [room_succ] at hn
  push Not at hn
  induction n with
  | zero => exact null_mono _ (Nat.zero_le _)
  | succ n ih =>
    intro v hv
    have hu : S v ∈ null S n := by
      rw [mem_null,← mul_apply_eq_comp,← pow_succ]
      exact hv
    have h := ih hu
    apply hn
    rw [pow_succ,mul_apply_eq_comp]
    exact h

def readout (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (n : ℕ) :
    null S n →ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := φ ((S^i.val) v.val)
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp

theorem read_inj (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H) (n : ℕ) :
    Function.Injective (readout (add T φ y) φ n) := by
  intro u v he
  apply Subtype.ext
  exact distinct hin φ y u.property v.property (fun j hj => congrFun he ⟨j,hj⟩)

theorem read_bij (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H)
    (hr : room (add T φ y) n) :
    Function.Bijective (readout (add T φ y) φ n) := by
  refine ⟨read_inj hin φ y n,?_⟩
  intro f
  obtain ⟨v,hv,he⟩ := prescribe hin φ y hr (fun j => if hj : j < n then f ⟨j,hj⟩ else 0)
  refine ⟨⟨v,hv⟩,?_⟩
  ext i
  change φ (((add T φ y)^i.val) v) = f i
  rw [he _ i.isLt, dite_eq_left i.isLt]

theorem finite_null (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H) (n : ℕ) :
    FiniteDimensional ℂ (null (add T φ y) n) :=
  FiniteDimensional.of_injective _ (read_inj hin φ y n)

theorem dim_le (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H) (n : ℕ) :
    Module.finrank ℂ (null (add T φ y) n) ≤ n := by
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective (read_inj hin φ y n)

theorem dim_eq (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H)
    (hr : room (add T φ y) n) :
    Module.finrank ℂ (null (add T φ y) n) = n := by
  rw [(LinearEquiv.ofBijective _ (read_bij hin φ y hr)).finrank_eq,
    Module.finrank_pi,Fintype.card_fin]

theorem dim_iff (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H) (n k : ℕ) :
    k ≤ Module.finrank ℂ (null (add T φ y) n) ↔ k ≤ n ∧ room (add T φ y) k := by
  let S := add T φ y
  have hf (m : ℕ) : FiniteDimensional ℂ (null S m) := finite_null hin φ y m
  constructor
  · intro hk
    refine ⟨hk.trans (dim_le hin φ y n), fun j hj => ?_⟩
    rw [← room_succ]
    by_contra hn
    have hu : null S n ≤ null S j := plateau hn n
    exact hj.not_ge (hk.trans ((Submodule.finrank_mono hu).trans (dim_le hin φ y j)))
  rintro ⟨hle,hr⟩
  exact (dim_eq hin φ y hr).ge.trans (Submodule.finrank_mono (null_mono S hle))

end MathLab.Pole
