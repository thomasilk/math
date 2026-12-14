import MathLab.PoleFinite

/-! A direction can contribute a nonzero spectral point only through its readings. Allow invisible tails of any finite length. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def last (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (v : H) (j : ℕ) : Prop :=
  ends S v ∧ φ ((S^j) v) ≠ 0 ∧ ∀ i > j, φ ((S^i) v) = 0

def available (S : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (k : ℕ) : Prop :=
  ∀ j < k, ∃ v : H, last S φ v j

theorem last.shorter (hl : last S φ v (k+1)) : last S φ (S v) k := by
  refine ⟨hl.1.step,?_,?_⟩
  · rw [← mul_apply_eq_comp,←pow_succ]
    exact hl.2.1
  intro i hi
  rw [← mul_apply_eq_comp,←pow_succ]
  exact hl.2.2 _ (by omega)

theorem last.lower (hl : last S φ v k) (hle : n ≤ k) : ∃ w : H, last S φ w n := by
  induction k,hle using Nat.le_induction generalizing v with
  | base => exact ⟨v,hl⟩
  | succ k _ ih => exact ih hl.shorter

theorem available_succ : available S φ (k+1) ↔ ∃ v : H, last S φ v k := by
  constructor
  · exact fun h => h k (Nat.lt_succ_self k)
  rintro ⟨v,hv⟩
  exact fun _ hj => hv.lower (Nat.le_of_lt_succ hj)

theorem available_down (hr : available S φ k) (hle : n ≤ k) : available S φ n :=
  fun _ hj => hr _ (hj.trans_le hle)

theorem observed (hin : Function.Injective T) (φ : H →L[ℂ] ℂ) (y : H) (k : ℕ) :
    available (add T φ y) φ k ↔ room (add T φ y) k := by
  constructor
  · intro ha j hj
    obtain ⟨v,⟨l,hl⟩,hne,_⟩ := ha j hj
    have hu : ((add T φ y)^j) v ≠ 0 := by intro e; exact hne (by rw [e,map_zero])
    by_contra hn
    rw [←room_succ] at hn
    exact hu (plateau hn l hl)
  intro hr j hj
  obtain ⟨v,hv,hn⟩ := hr j hj
  refine ⟨v,⟨j+1,hv⟩,seen (y:=y) hin ?_ hn,fun i hi => ?_⟩
  · rwa [← mul_apply_eq_comp, ← pow_succ']
  rw [lift_kill hv hi,map_zero]

theorem read_all (ha : available S φ k) (f : ℕ → ℂ) (hf : ∀ i ≥ k, f i = 0) :
    ∃ v : H, ends S v ∧ ∀ i, φ ((S^i) v) = f i := by
  induction k generalizing f with
  | zero => exact ⟨0,ends_zero _,fun i => by rw [map_zero,map_zero,hf _ (Nat.zero_le _)]⟩
  | succ k ih =>
    obtain ⟨u,hu,hn,ht⟩ := available_succ.mp ha
    let c := f k / φ ((S^k) u)
    let g : ℕ → ℂ := fun i => f i - c * φ ((S^i) u)
    have hg (i : ℕ) (hi : k ≤ i) : g i = 0 := by
      unfold g
      rcases hi.eq_or_lt with rfl | he
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
      rw [hf _ he,ht _ he,mul_zero,sub_zero]
    obtain ⟨w,hw,he⟩ := ih (available_down ha (Nat.le_succ k)) g hg
    refine ⟨w+c • u,hw.add (hu.smul c),fun i => ?_⟩
    rw [map_add,map_smul,map_add,map_smul,he,smul_eq_mul]
    exact sub_add_cancel _ _

theorem nil_code (hs : (S^k) v = 0) (φ : H →L[ℂ] ℂ) (i : ℕ) :
    (code S φ v k).coeff (i+1) = -φ ((S^i) v) := by
  rw [coeff_code]
  split_ifs with h
  · rfl
  rw [lift_kill hs (Nat.le_of_not_gt h),map_zero,neg_zero]

end MathLab.Pole
