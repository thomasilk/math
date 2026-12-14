import MathLab.DelayCoordinates

/-! For the equality examples these are all the common closed invariant spaces. Two different subsets of the available residues give different spaces. -/
noncomputable section
namespace MathLab.Delay
open Complex Topology Set Filter Metric

variable {d r : ℕ} {M : Submodule ℂ Seqs}

theorem classification (hr : 0 < r) (d : ℕ) (M : Submodule ℂ Seqs) :
    IsClosed (M : Set Seqs) ∧ preserves (device d) (injection d) r M ↔
      ∃ S : Set ℕ, S ⊆ Set.Iio (r.gcd (d+1)) ∧ M = coordinates (r.gcd (d+1)) S := by
  constructor
  · rintro ⟨hc,h⟩
    let g := r.gcd (d+1)
    let S := {t : ℕ | ∃ y ∈ M, ∃ k : ℕ, y k ≠ 0 ∧ k%g = t}
    refine ⟨S,?_,le_antisymm ?_ ?_⟩
    · rintro _ ⟨_,_,k,_,rfl⟩
      exact Nat.mod_lt k (Nat.gcd_pos_of_pos_left _ hr)
    · intro y hy k hk
      exact ⟨y,hy,k,hk,rfl⟩
    · intro x hx
      apply supported_mem hc
      intro i hi
      obtain ⟨y,hy,k,hk,he⟩ := hx i hi
      exact whole_class hr hc h hy hk he
  · rintro ⟨S,_,rfl⟩
    exact ⟨coordinates_closed _ _, coordinates_preserved hr d S⟩

theorem coordinates_unique {g : ℕ} {A B : Set ℕ}
    (ha : A ⊆ Set.Iio g) (hb : B ⊆ Set.Iio g)
    (hh : coordinates g A = coordinates g B) : A = B := by
  have he (S : Set ℕ) (i : ℕ) (hi : i < g) : spike i ∈ coordinates g S ↔ i ∈ S := by
    constructor
    · intro h
      simpa only [Nat.mod_eq_of_lt hi] using h i (by simp [spike_apply])
    · intro h k hk
      have hk' : k = i := by
        by_contra hn
        exact hk (by rw [spike_apply, ite_eq_right hn])
      rwa [hk', Nat.mod_eq_of_lt hi]
  ext i
  constructor
  · intro hi
    rwa [← he B i (ha hi), ← hh, he A i (ha hi)]
  · intro hi
    rwa [← he A i (hb hi), hh, he B i (hb hi)]

theorem no_pair (d : ℕ) : ¬ share (device d) (injection d) := by
  intro hh
  obtain ⟨M,hm,h⟩ := hh.at_length 1
  obtain ⟨y,hy,hn⟩ := M.ne_bot_iff.mp hm.1
  have hu : ∃ k, y k ≠ 0 := by
    by_contra! h
    exact hn (ZeroAtInftyContinuousMap.ext h)
  obtain ⟨k,hk⟩ := hu
  apply hm.2.1
  apply Submodule.eq_top_iff'.mpr
  intro z
  apply supported_mem hm.2.2
  intro i _
  exact whole_class zero_lt_one hm.2.2 h hy hk (by simp [Nat.ModEq, Nat.mod_one])

theorem lengths_exact (hr : 0 < r) (d : ℕ) :
    shareAt (device d) (injection d) r ↔ 1 < r.gcd (d+1) := by
  exact (period_iff hr (Nat.succ_pos d) (feed_ne d) observe_ne (period d)).trans
    (or_iff_right (no_pair d))

end MathLab.Delay
