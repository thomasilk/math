import MathLab.PoleLevels

/-! Finite kernels are coordinatized by the readings. When the kernels grow for k levels, any ordered k readings can be prescribed. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

/-- Each of the first k inclusions of successive kernels is strict. -/
def room (S : H →L[ℂ] H) (k : ℕ) : Prop :=
  ∀ j < k, ∃ u : H, (S^(j+1)) u = 0 ∧ (S^j) u ≠ 0

theorem room_of (hk : (S^k) v = 0) (hn : ∀ j < k, (S^j) v ≠ 0) : room S k := by
  intro j hj
  let l := k - (j+1)
  refine ⟨(S^l) v,?_,?_⟩
  · rw [← mul_apply_eq_comp, ← pow_add,show j + 1 + l = k by unfold l;omega,hk]
  · rw [← mul_apply_eq_comp, ← pow_add]
    exact hn _ (by unfold l;omega)

theorem room_short (h : room S k) (hle : n ≤ k) : room S n :=
  fun j hj => h j (hj.trans_le hle)

theorem distinct (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H)
    (hu : ((add T φ y)^k) u = 0) (hv : ((add T φ y)^k) v = 0)
    (he : ∀ j < k, φ (((add T φ y)^j) u) = φ (((add T φ y)^j) v)) : u = v := by
  let S := add T φ y
  have hd : ∀ n : ℕ, n ≤ k → (S^n) (u-v) = 0 := by
    intro n hn
    induction hn using Nat.decreasingInduction with
    | self =>
      rw [map_sub,show (S^k) u = 0 from hu,show (S^k) v = 0 from hv,sub_zero]
    | of_succ j hj ih =>
      rw [pow_succ',mul_apply_eq_comp] at ih
      by_contra hne
      have hh := seen hin ih hne
      rw [map_sub,map_sub] at hh
      exact hh (sub_eq_zero.mpr (he j hj))
  exact sub_eq_zero.mp (by simpa only [pow_zero,one_apply_eq_self] using hd 0 (Nat.zero_le k))

theorem prescribe (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H)
    (h : room (add T φ y) k) (f : ℕ → ℂ) :
    ∃ v : H, ((add T φ y)^k) v = 0 ∧
      ∀ j < k, φ (((add T φ y)^j) v) = f j := by
  induction k generalizing f with
  | zero => exact ⟨0,map_zero _,fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
    let S := add T φ y
    obtain ⟨u,hu,hn⟩ := h k (Nat.lt_succ_self _)
    have hne : φ ((S^k) u) ≠ 0 :=
      seen hin (by rw [← mul_apply_eq_comp, ← pow_succ']; exact hu) hn
    let c := f k / φ ((S^k) u)
    obtain ⟨v,hv,he⟩ := ih (room_short h (Nat.le_succ k)) (fun j => f j - c * φ ((S^j) u))
    refine ⟨v+c • u,?_,?_⟩
    · rw [map_add,map_smul,hu,lift_kill hv (Nat.le_succ _),smul_zero,add_zero]
    intro j hj
    rw [map_add,map_smul,map_add,map_smul,smul_eq_mul]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj'
    · rw [hv,map_zero,zero_add]
      exact div_mul_cancel₀ _ hne
    · rw [he j hj']
      exact sub_add_cancel _ _

theorem same_code (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H)
    (hu : ((add T φ y)^k) u = 0) (hv : ((add T φ y)^k) v = 0)
    (he : code (add T φ y) φ u k = code (add T φ y) φ v k) : u = v := by
  apply distinct hin φ y hu hv
  intro j hj
  have hh := congrArg (fun p : ℂ[X] => p.coeff (j+1)) he
  simp only [coeff_code,ite_eq_left hj, neg_inj] at hh
  exact hh

theorem prescribe_poly (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H)
    (h : room (add T φ y) k) (p : ℂ[X]) (h0 : p.eval 0 = 1) (hd : p.natDegree ≤ k) :
    ∃ v : H, ((add T φ y)^k) v = 0 ∧ code (add T φ y) φ v k = p := by
  obtain ⟨v,hv,he⟩ := prescribe hin φ y h (fun j => -p.coeff (j+1))
  refine ⟨v,hv,?_⟩
  ext (_|j)
  · rw [coeff_zero,coeff_zero_eq_eval_zero,h0]
  · rw [coeff_code]
    split_ifs with hj
    · rw [he j hj,neg_neg]
    · exact (natDegree_le_iff_coeff_eq_zero.mp hd _ (by omega)).symm

end MathLab.Pole
