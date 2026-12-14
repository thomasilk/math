import MathLab.PolePreserve

/-! The closed orbit of a vector with a finite list contains the center and the corresponding levels. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

open Delay
variable {M : Submodule ℂ H} {L J : Multiset ℂ}

theorem all_levels (hin : Function.Injective T) (hs : stable (add T φ y) M)
    (hu : u ∈ M) (he : (add T φ y^k) u = 0)
    (hl : ∀ j < k, (add T φ y^j) u ≠ 0) (hv : (add T φ y^k) v = 0) : v ∈ M := by
  let S := add T φ y
  induction k generalizing u v with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hv
    rw [hv]
    exact M.zero_mem
  | succ k ih =>
    have hp : φ ((S^k) u) ≠ 0 := seen hin
      (by rw [←mul_apply_eq_comp,←pow_succ'];exact he) (hl k (Nat.lt_succ_self _))
    let c := φ ((S^k) v) / φ ((S^k) u)
    have hw : (S^k) (v-c • u) = 0 := by
      by_contra hn
      have hh : φ ((S^k) (v-c • u)) ≠ 0 := seen hin
        (by rw [←mul_apply_eq_comp,←pow_succ',map_sub,map_smul,hv,he,smul_zero,sub_zero]) hn
      apply hh
      unfold c
      rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp,sub_self]
    have hi := ih (hs _ hu) (by rw [←mul_apply_eq_comp,←pow_succ];exact he)
      (fun j hj => by rw [←mul_apply_eq_comp,←pow_succ]; exact hl _ (by omega)) hw
    simpa only [sub_add_cancel] using M.add_mem hi (M.smul_mem c hu)

variable [CompleteSpace H]

theorem orbit_test (h : Quasi T) (hin : Function.Injective T)
    (hx : over T φ x y) (hL : (0:ℂ) ∉ L) (hl : realizes (add T φ x) L)
    (hc : IsClosed (M : Set H)) (hs : stable T M) :
    x ∈ M ↔ y ∈ M ∧ null (add T φ y) L.card ≤ M := by
  have he := level_count h hin hx hL hl
  have hv := (he L.card).mpr le_rfl
  constructor
  · intro hm
    have hy := center_in h hin hx.1 hc hs hm hv
    exact ⟨hy,fun _ hz => all_levels hin (feedback_in hs hy φ)
      (M.sub_mem hm hy) hv (fun j hj => mt (he j).mp hj.not_ge) hz⟩
  rintro ⟨hy,hn⟩
  simpa only [sub_add_cancel] using M.add_mem (hn (show x-y ∈ null (add T φ y) L.card from hv)) hy

theorem shared_mono (h : Quasi T) (hin : Function.Injective T)
    (hL : (0:ℂ) ∉ L) (hl : realizes (add T φ x) L)
    (hJ : (0:ℂ) ∉ J) (hj : realizes (add T φ v) J)
    (hr : related T φ x v) (hle : J.card ≤ L.card)
    (hc : IsClosed (M : Set H)) (hs : stable T M) (hm : stable (add T φ x) M) :
    stable (add T φ v) M := by
  by_cases hz : ∀ w ∈ M, φ w = 0
  · intro w hw
    rw [feedback,hz w hw,zero_smul,add_zero]
    exact hs _ hw
  push Not at hz
  obtain ⟨w,hw,hp⟩ := hz
  have hex : x ∈ M := by
    apply (M.smul_mem_iff hp).mp
    have ha := hm w hw
    rw [feedback] at ha
    simpa using M.sub_mem ha (hs w hw)
  have hu := (finite_list h φ x).mpr ⟨L,hL,hl⟩
  obtain ⟨y,hx⟩ := finite_center h φ x ((finite_spectrum h _ _).mp hu)
  obtain ⟨hy,hn⟩ := (orbit_test h hin hx hL hl hc hs).mp hex
  apply feedback_in hs
  exact (orbit_test h hin ((same_family hx).mp hr) hJ hj hc hs).mpr
    ⟨hy,(null_mono _ hle).trans hn⟩

end MathLab.Pole
