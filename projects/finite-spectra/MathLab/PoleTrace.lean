import MathLab.PoleReplacement

/-! Within one family the sum of the nonzero eigenvalues changes by exactly the change in the trace of the rank-one term. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

theorem index_one (L : Multiset ℂ) : (index L).coeff 1 = -L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp [index,coeff_one]
  | cons b L ih =>
    rw [index_cons,sub_mul,one_mul,mul_assoc,coeff_sub,ih,coeff_C_mul,
      show ((Polynomial.X : ℂ[X]) * index L).coeff 1 = (index L).coeff 0 from coeff_X_mul (index L) 0,
      coeff_zero_eq_eval_zero,index_zero,mul_one,Multiset.sum_cons]
    ring

theorem square_zero (φ : H →L[ℂ] ℂ) (v : H) :
    (φ.smulRight v)^2 = 0 ↔ φ v = 0 := by
  have he : (φ.smulRight v)^2 = φ v • φ.smulRight v := by
    ext z
    rw [sq,mul_apply_eq_comp,smul_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply,map_smul,smul_eq_mul,← smul_smul,smul_comm]
  rw [he]
  constructor
  · intro hn
    by_contra hv
    have hu := (smul_eq_zero.mp hn).resolve_left hv
    have hh : φ v • v = 0 := DFunLike.congr_fun hu v
    exact hv (by rw [(smul_eq_zero.mp hh).resolve_left hv,map_zero])
  intro hv
  rw [hv,zero_smul]

variable [CompleteSpace H] {L M : Multiset ℂ}

theorem trace_center (h : Quasi T) (hL : (0:ℂ) ∉ L)
    (hx : realizes (add T φ x) L) (ho : over T φ x y) :
    φ (x-y) = L.sum := by
  have hp := (index_iff h hL).mpr ⟨ho,hx⟩
  have hu := (coefficients h ho _ (index_zero L)).mp hp 0
  rwa [pow_zero,one_apply_eq_self,zero_add,index_one,neg_neg] at hu

theorem trace_change (h : Quasi T) (hL : (0:ℂ) ∉ L)
    (hx : realizes (add T φ x) L) (hM : (0:ℂ) ∉ M)
    (hv : realizes (add T φ v) M) (hr : related T φ x v) :
    φ v - φ x = M.sum - L.sum := by
  have hf := (finite_list h φ x).mpr ⟨L,hL,hx⟩
  obtain ⟨y,hy⟩ := finite_center h φ x ((finite_spectrum h φ x).mp hf)
  rw [← trace_center h hL hx hy, ← trace_center h hM hv ((same_family hy).mp hr),
    map_sub,map_sub]
  ring

theorem related_ne (h : Quasi T) (hin : Function.Injective T) (hx : x ≠ 0)
    (hr : related T φ x v) : v ≠ 0 := by
  intro hv
  subst v
  obtain ⟨M,hM,he,hs⟩ := hr.symm
  have hh : add T φ 0 = T := by ext w; simp
  rw [hh] at hs
  rw [sub_zero] at he
  obtain ⟨n,hn⟩ := killed h hM hs he
  exact hx (power_inj hin _ (hn.trans (map_zero _).symm))

theorem square_assignment (h : Quasi T) (hin : Function.Injective T)
    (hx : x ≠ 0) (hf : φ ≠ 0) (hL : (0:ℂ) ∉ L) (hl : realizes (add T φ x) L)
    (hM : (0:ℂ) ∉ M) :
    (∃ v : H, related T φ x v ∧ realizes (add T φ v) M ∧
      Module.rank ℂ (LinearMap.range (φ.smulRight v).toLinearMap) = 1 ∧
      (φ.smulRight v)^2 = 0) ↔
      room (add T φ x) (M.card-L.card) ∧ M.sum = L.sum - φ x := by
  constructor
  · rintro ⟨v,hr,he,_,hs⟩
    refine ⟨?_,?_⟩
    · rw [← observed hin,single_test,← replace_list h hL hl hM]
      exact ⟨v,hr,he⟩
    have hh := trace_change h hL hl hM he hr
    rw [(square_zero φ v).mp hs] at hh
    linear_combination -hh
  rintro ⟨hc,hs⟩
  obtain ⟨v,⟨hr,he⟩,_⟩ := (exact_replacement h hin hL hl hM).mpr hc
  refine ⟨v,hr,he,Delay.rank_one (related_ne h hin hx hr) hf,(square_zero φ v).mpr ?_⟩
  have hh := trace_change h hL hl hM he hr
  rw [hs] at hh
  linear_combination hh

end MathLab.Pole
