import MathLab.DelayRule

/-! When the block length and the return period have a common factor, a closed subspace survives. For coprime lengths, a shared subspace at one step is necessary and sufficient. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T F : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x : H} {r m : ℕ}

def share (T F : H →L[ℂ] H) : Prop :=
  ∃ M : Submodule ℂ H, middle M ∧ stable T M ∧ stable F M

def shareAt (T F : H →L[ℂ] H) (r : ℕ) : Prop :=
  ∃ M : Submodule ℂ H, middle M ∧ preserves T F r M

theorem share.at_length (h : share T F) (r : ℕ) : shareAt T F r := by
  obtain ⟨M,hm,ht,hf⟩ := h
  refine ⟨M,hm,fun a y hy => ?_⟩
  induction r with
  | zero => exact hy
  | succ k ih =>
    rw [block]
    exact M.add_mem (ht _ ih) (M.smul_mem _ (hf _ ih))

theorem from_orbit {M : Submodule ℂ H} (hm : middle M) (hx : x ≠ 0)
    (hu : ∀ j : ℕ, (T^j) x ∈ M) (φ : H →L[ℂ] ℂ) : share T (φ.smulRight x) := by
  let V := Submodule.span ℂ (Set.range fun j : ℕ => (T^j) x)
  have he : x ∈ V := Submodule.subset_span ⟨0, by simp⟩
  have hs : MapsTo T (V : Set H) (V : Set H) := by
    intro z h
    change z ∈ V at h
    change T z ∈ V
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact Submodule.subset_span ⟨j+1,by simp only [pow_succ', mul_apply_eq_comp]⟩
    | zero => rw [map_zero]; exact V.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact V.add_mem hy hz
    | smul a y _ hy => rw [map_smul]; exact V.smul_mem a hy
  have hb : V ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hu j
  have hc : V.topologicalClosure ≤ M := closure_minimal hb hm.2.2
  have hv := V.le_topologicalClosure he
  refine ⟨V.topologicalClosure, ⟨V.topologicalClosure.ne_bot_iff.mpr ⟨x,hv,hx⟩, ?_,
    V.isClosed_topologicalClosure⟩, fun _ h => hs.closure T.continuous h,
    fun y _ => V.topologicalClosure.smul_mem (φ y) hv⟩
  intro ht
  exact hm.2.1 (top_le_iff.mp (ht ▸ hc))

theorem common_factor {d : ℕ} (hd : 0 < d) (hx : x ≠ 0) (hf : φ ≠ 0)
    (hs : ∀ i : ℕ, φ ((T^i) x) ≠ 0 → d+1 ∣ i+1) (hr : d+1 ∣ r) :
    shareAt T (φ.smulRight x) r := by
  have he : x ∈ hidden T φ d := by
    intro k j hj
    rw [← mul_apply_eq_comp, ← pow_mul, ← pow_add]
    by_contra hn
    have hu := hs _ hn
    rw [add_right_comm] at hu
    have ha := Nat.le_of_dvd (Nat.succ_pos j)
      ((Nat.dvd_add_left (Nat.dvd_mul_right (d+1) k)).mp hu)
    omega
  have ht : hidden T φ d ≠ ⊤ := by
    intro hu
    apply hf
    ext1 y
    have hy : y ∈ hidden T φ d := by rw [hu]; exact Submodule.mem_top
    have ha := hy 0 0 hd
    rwa [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self] at ha
  have hp : preserves T (φ.smulRight x) (d+1) (hidden T φ d) := fun a _ hy =>
    hidden_block he a hy
  exact ⟨hidden T φ d, ⟨(hidden T φ d).ne_bot_iff.mpr ⟨x,he,hx⟩,ht,hidden_closed _ _ _⟩,
    hp.multiple hr⟩

theorem period_iff (hr : 0 < r) (hm : 0 < m) (hx : x ≠ 0) (hf : φ ≠ 0)
    (hs : ∀ i : ℕ, φ ((T^i) x) ≠ 0 ↔ m ∣ i+1) :
    shareAt T (φ.smulRight x) r ↔ share T (φ.smulRight x) ∨ 1 < r.gcd m := by
  constructor
  · rintro ⟨M,hM,hp⟩
    by_cases hd : 1 < r.gcd m
    · exact Or.inr hd
    left
    have hg : r.gcd m = 1 := by have := Nat.gcd_pos_of_pos_left m hr; omega
    obtain ⟨y,hy,hn⟩ := M.ne_bot_iff.mp hM.1
    by_cases he : ∃ k : ℕ, φ ((T^k) y) ≠ 0
    · obtain ⟨k,hk⟩ := he
      apply from_orbit hM hx _ φ
      intro j
      exact ((block_iff hr hm hs).mp hp).2 y hy k j hk (by rw [hg]; exact one_dvd _)
    · push Not at he
      obtain ⟨V,hv,ht,_,hu⟩ := closed_orbit hn hf he
      refine ⟨V,hv,ht,fun z hz => ?_⟩
      rw [ContinuousLinearMap.smulRight_apply, hu z hz, zero_smul]
      exact V.zero_mem
  · rintro (he | hd)
    · exact he.at_length r
    obtain ⟨d,hg⟩ := Nat.exists_eq_succ_of_ne_zero (show r.gcd m ≠ 0 by omega)
    change r.gcd m = d+1 at hg
    apply common_factor (d:=d) (by omega) hx hf
    · intro i hi
      rw [← hg]
      exact (Nat.gcd_dvd_right r m).trans ((hs i).mp hi)
    · rw [← hg]
      exact Nat.gcd_dvd_left _ _

end MathLab.Delay
