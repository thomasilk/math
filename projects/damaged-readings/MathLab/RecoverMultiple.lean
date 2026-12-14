module

public import MathLab.RecoverAddValue

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {f : Curve K I} {r : I → ℤ} {d : ℤ} {A B : Motion K I} {W : Reports K I}
  {s : Finset K} {p : K[X]} {n : ℕ}

def along (f : Curve K I) : K[X] →ₗ[K] Curve K I where
  toFun p i := p * f i
  map_add' p q := by ext i : 1; simp [add_mul]
  map_smul' c p := by ext i : 1; simp

omit [Fintype I] in
theorem along_inj (hf : f ∉ A.vectors) : Injective (along f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra h
  exact hf ((A.cancel p h f).mp (show along f p ∈ A.vectors from hp ▸ A.vectors.zero_mem))

omit [Fintype I] in
theorem preserves_fits (hf : f ∈ fits s W r d) (hp : p ∈ degreeLT K (n+1)) :
    along f p ∈ fits s W r (d+n) := by
  obtain ⟨hc,hv⟩ := mem_fits.mp hf
  have he : within p n := by
    rw [within_iff,show ((n:ℤ)+1).toNat = n+1 by omega]
    exact hp
  refine mem_fits.mpr ⟨fun i => (he.mul (hc i)).mono (by omega),fun a ha => ?_⟩
  have hh := scale p a f
  change atPoint a (fun i => p*f i) ∈ W a
  rw [hh]
  exact (W a).smul_mem _ (hv a ha)

theorem many_more (hAB : A.vectors ≤ B.vectors) (h : f ∈ B.vectors)
    (ha : f ∉ A.vectors) (hf : f ∈ fits s W r d) (n : ℕ) :
    finrank K (A.joint s W r (d+n)) + (n+1) ≤ finrank K (B.joint s W r (d+n)) := by
  let L := (degreeLT K (n+1)).map (along f)
  have he : finrank K L = n+1 := by
    rw [show L = _ from rfl,
      ← (Submodule.equivMapOfInjective (along f) (along_inj ha) (degreeLT K (n+1))).finrank_eq,
      (degreeLTEquiv K _).finrank_eq,finrank_pi,Fintype.card_fin]
  have h0 : (A.joint s W r (d+n)) ⊓ L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨_,hm⟩,p,_,rfl⟩
    by_cases hq : p = 0
    · rw [hq,map_zero]
    exact (ha ((A.cancel p hq f).mp hm)).elim
  have h₁ : A.joint s W r (d+n) ⊔ L ≤ B.joint s W r (d+n) := by
    refine sup_le (inf_le_inf le_rfl hAB) ?_
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨preserves_fits hf hp,B.times p h⟩
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (A.joint s W r (d+n)) L
  rw [h0,finrank_bot,add_zero,he] at h₂
  exact h₂.ge.trans (Submodule.finrank_mono h₁)

end MathLab.Recovery

