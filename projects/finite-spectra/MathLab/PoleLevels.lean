import MathLab.PoleChain
import MathLab.PolePoly

/-! Each finite level gives a polynomial. Its degree measures the least number of iterations needed to kill the displacement. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

theorem lift_kill (hk : (S^k) v = 0) (hn : k ≤ n) : (S^n) v = 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,pow_add,mul_apply_eq_comp,hk,map_zero]

theorem exact_degree (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H)
    (hk : ((add T φ y)^k) v = 0) :
    ∀ n : ℕ, ((add T φ y)^n) v = 0 ↔ (code (add T φ y) φ v k).natDegree ≤ n := by
  intro n
  let S := add T φ y
  let p := code S φ v k
  change (S^n) v = 0 ↔ p.natDegree ≤ n
  constructor
  · intro hn
    rw [natDegree_le_iff_coeff_eq_zero]
    rintro (_|j) hj
    · omega
    · unfold p
      rw [coeff_code, lift_kill hn (show n ≤ j by omega)]
      simp
  intro hn
  suffices ∀ m : ℕ, n ≤ m → (S^m) v = 0 → (S^n) v = 0 from
    this (max n k) (le_max_left _ _) (lift_kill hk (le_max_right n k))
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact id
  | succ m hm ih =>
    intro he
    apply ih
    rcases le_or_gt k m with hkm | hmk
    · exact lift_kill hk hkm
    rw [pow_succ', mul_apply_eq_comp] at he
    by_contra hne
    have hc := natDegree_le_iff_coeff_eq_zero.mp hn (m+1) (by omega)
    unfold p at hc
    rw [coeff_code, ite_eq_left hmk] at hc
    exact (neg_ne_zero.mpr (seen hin he hne)) hc

variable [CompleteSpace H]

theorem atLevel.factor (h : Quasi T) (hy : Quasi (add T φ y))
    (hk : atLevel T φ x y k) (z : ℂ) :
    det T φ x z = det T φ y z * (code (add T φ y) φ (x-y) k).eval z :=
  (ratio h hy x z).trans (congrArg (det T φ y z * ·) (code_det hy φ hk z))

theorem center_finite (h : Quasi T) (ho : over T φ x y) :
    (eig (add T φ x)).Finite := by
  obtain ⟨hy,k,hk⟩ := ho
  rw [finite_iff h]
  apply (finite_setOfPred_isRoot (code_ne (add T φ y) φ (x-y) k)).subset
  intro z hz
  change det T φ x z = 0 at hz
  rw [atLevel.factor h hy hk z] at hz
  exact (mul_eq_zero.mp hz).resolve_left ((center_iff h).mp hy z)

theorem centers (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) :
    (eig (add T φ x)).Finite ↔ ∃ y : H, over T φ x y :=
  ⟨finite_center h φ x, by rintro ⟨y,hy⟩; exact center_finite h hy⟩

theorem collapse (h : Quasi T) (hin : Function.Injective T)
    (hy : Quasi (add T φ y)) (hx : Quasi (add T φ x)) (hk : atLevel T φ x y k) :
    x = y := by
  let p := code (add T φ y) φ (x-y) k
  have hp : p.degree = 0 := by
    by_contra hne
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p hne
    apply (center_iff h).mp hx z
    rw [atLevel.factor h hy hk z,show (code (add T φ y) φ (x-y) k).eval z = 0 from hz,mul_zero]
  have hn := natDegree_eq_zero_iff_degree_le_zero.mpr hp.le
  have h0 := (exact_degree hin φ y hk 0).mpr hn.le
  simpa only [pow_zero,one_apply_eq_self,sub_eq_zero] using h0

theorem unique (h : Quasi T) (hin : Function.Injective T)
    (hy : over T φ x y) (hv : over T φ x v) : y = v := by
  obtain ⟨hy,n,hn⟩ := hy
  obtain ⟨hv,k,hk⟩ := hv
  induction n generalizing x k with
  | zero =>
    have he : x = y := by simpa only [atLevel,pow_zero,one_apply_eq_self,sub_eq_zero] using hn
    subst x
    exact collapse h hin hv hy hk
  | succ n ih =>
    cases k with
    | zero =>
      have he : x = v := by simpa only [atLevel,pow_zero,one_apply_eq_self,sub_eq_zero] using hk
      subst x
      exact (collapse h hin hy hv hn).symm
    | succ k =>
      by_cases hx : Quasi (add T φ x)
      · exact (collapse h hin hy hx hn).symm.trans (collapse h hin hv hx hk)
      rw [center_iff h] at hx
      push Not at hx
      obtain ⟨a,ha⟩ := hx
      obtain ⟨z,u,s⟩ := strip h ha
      exact ih (x:=z) (k:=k) (s.down y hy hn) (s.down v hv hk)

end MathLab.Pole
