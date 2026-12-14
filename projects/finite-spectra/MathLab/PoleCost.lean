import MathLab.PoleSignals
import MathLab.PoleOutput

/-! Moving the whole list back to zero restores one observable position for each occurrence. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

variable [CompleteSpace H] {L : Multiset ℂ}

theorem deflate_list (h : Quasi T) {b : ℂ} (hb : b ≠ 0)
    (hp : assigned T φ x y (index (b ::ₘ L))) :
    ∃ (v u : H), Step T φ b⁻¹ x v u ∧ assigned T φ v y (index L) := by
  have hx : det T φ x b⁻¹ = 0 := by
    rw [hp.2,index_cons,eval_mul,eval_sub,eval_one,eval_mul,eval_C,eval_X,
      mul_inv_cancel₀ hb,sub_self,zero_mul,mul_zero]
  obtain ⟨v,u,s⟩ := strip h hx
  have hr : related T φ v x := by
    apply ends.related
    refine ⟨1,?_⟩
    rw [pow_one,s.diff,sub_right_comm,sub_self,zero_sub,map_neg,map_smul,s.kill,
      smul_zero,neg_zero]
  have ho : over T φ v y := (same_family hp.1).mp hr.symm
  have hd := (entire h φ y).continuous
  refine ⟨v,u,s,ho,?_⟩
  apply congrFun
  apply Continuous.ext_on (dense_compl_singleton b⁻¹) (entire h φ v).continuous
    (show Continuous (fun z : ℂ => det T φ y z * (index L).eval z) by fun_prop)
  intro z hz
  have hn : 1 - z*b ≠ 0 := by
    rw [sub_ne_zero,ne_comm]
    intro he
    exact (show z ≠ b⁻¹ from hz) (mul_right_cancel₀ hb (he.trans (inv_mul_cancel₀ hb).symm))
  have he := hp.2 z
  rw [s.factor h,inv_inv,index_cons,eval_mul,eval_sub,eval_one,eval_mul,eval_C,eval_X,
    mul_comm b z,← mul_assoc,mul_comm (det T φ y z),mul_assoc] at he
  exact mul_left_cancel₀ hn he

theorem equal_slots (h : Quasi T) (ho : over T φ x y) (hx : Quasi (add T φ x))
    (n : ℕ) : available (add T φ x) φ n ↔ available (add T φ y) φ n := by
  let M := Multiset.replicate n (1:ℂ)
  have hn : (0:ℂ) ∉ M := by simp [M,Multiset.mem_replicate]
  have hc : M.card = n := Multiset.card_replicate n _
  have hx' : over T φ x x := ⟨hx,0,by simp [atLevel]⟩
  rw [← hc,← visible_list h hx hn,← visible_list h ho.1 hn]
  exact exists_congr (fun _ => and_congr_left' ((same_family hx').symm.trans (same_family ho)))

theorem cost (h : Quasi T) (hL : (0:ℂ) ∉ L)
    (hp : assigned T φ x y (index L)) (n : ℕ) :
    available (add T φ x) φ n ↔ available (add T φ y) φ (n+L.card) := by
  induction L using Multiset.induction_on generalizing x n with
  | empty =>
    have hz : Quasi (add T φ x) := by
      rw [center_iff h]
      intro z
      rw [hp.2,show index 0 = 1 by simp [index],eval_one,mul_one]
      exact (center_iff h).mp hp.1.1 _
    simpa only [Multiset.card_zero,Nat.add_zero] using equal_slots h hp.1 hz n
  | cons b L ih =>
    have hb : b ≠ 0 := fun e => hL (by simp [e])
    obtain ⟨v,u,s,he⟩ := deflate_list h hb hp
    rw [s.visible,ih (fun h => hL (Multiset.mem_cons_of_mem h)) he,
      Multiset.card_cons,show n + 1 + L.card = n+(L.card+1) by omega]

end MathLab.Pole
