module

public import MathLab.WaveUnscale
public import MathLab.WaveShape
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! The upper bound holds for arbitrary index sets, including the assertion of finiteness.
The finite configurations are necessarily affinely independent. -/
@[expose] public section

noncomputable section
namespace MathLab.Waves
open Complex ExpCycle

open Filter

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ}

theorem finite_bound (δ : Discrepancy) (hd : Module.finrank ℝ E = 2*m+1) (hm : 0 < m)
    (w : ι → E) (he : ∀ i j, i ≠ j → ∃ k : ℕ, ballValue k (w i - w j) = 0) :
    Nonempty (ι ↪ Fin (2*m+2)) := by
  classical
  have hc : ∀ {α : Type} [Fintype α], (α ↪ ι) → Fintype.card α ≤ 2*m+2 := by
    intro α _ e
    exact ball_bound δ hd hm (w ∘ e) (fun i j hij => he _ _ (e.injective.ne hij))
  by_cases hf : Finite ι
  · let := Fintype.ofFinite ι
    exact Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin];exact hc (.refl ι))
  · have := not_finite_iff_infinite.mp hf
    let e : Fin (2*m+3) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
    have h := hc e
    rw [Fintype.card_fin] at h
    omega

theorem affine (δ : Discrepancy) (hd : Module.finrank ℝ E = 2*m+1) (hm : 0 < m)
    (w : ι → E) (he : ∀ i j, i ≠ j → ∃ k : ℕ, ballValue k (w i - w j) = 0) :
    AffineIndependent ℝ w := by
  classical
  obtain ⟨e⟩ := finite_bound δ hd hm w he
  let := Fintype.ofInjective e e.injective
  rcases isEmpty_or_nonempty ι with hem|hne
  · exact affineIndependent_of_subsingleton ℝ w
  let o := Classical.choice hne
  rw [affineIndependent_iff_linearIndependent_vsub ℝ w o]
  let T := { i : ι // i ≠ o }
  let f : T → E := fun i => w i - w o
  have hw (i j : ι) (hij : i ≠ j) : ‖w i-w j‖ ∈ admissible (2*I) := by
    obtain ⟨k,hk⟩ := he i j hij
    obtain ⟨hp,hr⟩ := ball_root hd hk
    exact ⟨hp,m+k,by omega,hr⟩
  let u := fun i : T => (⟨‖f i‖,hw i o i.2⟩ : admissible (2*I))
  let v : T → T → admissible (2*I) := fun i j =>
    if h : i = j then u i else ⟨_, hw i j fun hh => h (Subtype.ext hh)⟩
  have ha := (positive_mix δ twoI_ne).restrictScalars (algebraMap ℚ Liouvillian).injective
  apply independent_vectors (u := u) (v := v) (w := f) (c := 2*I) ha (fun _ => rfl)
  intro i j hij
  simp only [v,f,dite_eq_right hij,sub_sub_sub_cancel_right]

theorem realization (hd : Module.finrank ℝ E = 2*m+1)
    (hc : Nonempty (ι ↪ Fin (2*m+2))) (k : ι → ι → ℕ) (hs : ∀ i j, k i j = k j i) :
    ∃ z : ι → E, ∀ i j, i ≠ j → ballValue (k i j) (z i-z j) = 0 := by
  obtain ⟨e⟩ := hc
  let := Fintype.ofInjective e e.injective
  have ht := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fin] at ht
  obtain ⟨_,z,h⟩ := (shape hd ht (fun _ => (0:ℝ)) k hs zero_lt_one).exists
  exact ⟨z,fun i j hij => (h i j hij).1⟩

theorem criterion (δ : Discrepancy) (hd : Module.finrank ℝ E = 2*m+1)
    (hm : 0 < m) (k : ι → ι → ℕ) :
    (∃ z : ι → E, ∀ i j, i ≠ j → ballValue (k i j) (z i-z j) = 0) ↔
      Nonempty (ι ↪ Fin (2*m+2)) ∧ ∀ i j, k i j = k j i := by
  refine ⟨?_,fun h => realization hd h.1 k h.2⟩
  rintro ⟨z,hz⟩
  refine ⟨finite_bound δ hd hm z (fun i j hij => ⟨_,hz i j hij⟩),?_⟩
  intro i j
  by_cases h : i = j
  · rw [h]
  exact ball_index δ hd hm (hz i j h) (hz j i (Ne.symm h)) (norm_sub_rev _ _)

end MathLab.Waves

