module

public import MathLab.RecoverInside

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {s : Finset K} {W : Reports K I} {r : I → ℤ} {d : ℤ}
    {P : Space K I} {y : K} {x : I → K} {A : Motion K I} {k : ℕ}

/-- The reported location is allowed to coincide with the prediction.
A missing value then comes from a degree-(d-1) fit off that site, whose
product with X-y is a genuinely new fit of degree d. -/
theorem add_direction (hn : x ∉ A.plane y) (ho : x ∈ offered s W r y d) :
    ∃ B : Motion K I, B.plane y = withLine (A.plane y) x ∧ B.rank = A.rank+1 ∧
      B.price s W r ≤ A.price s W r + d := by
  rcases (alternatives _ _ _ _ _ _).mp ho with ⟨f,hf,rfl⟩|⟨g,hg,rfl⟩
  · exact ⟨A.extend f,Motion.extended_plane hn,Motion.extended_rank hn,extend_bound hn hf⟩
  · have he := Motion.extended_rank hn
    refine ⟨A.extend g,Motion.extended_plane hn,he,?_⟩
    refine increment_bound (A.subset_extend g) he ?_ ?_ (erase_to_shift hg)
    · exact (A.extend g).affix.mpr (A.new_direction g)
    exact fun hh => hn ⟨g,A.affix.mp hh,rfl⟩

theorem pick_direction (hg : inside s W r y P d = P) (hn : ¬ P ≤ A.plane y) :
    ∃ B : Motion K I, A.plane y ≤ B.plane y ∧ B.plane y ≤ A.plane y ⊔ P ∧
      B.rank = A.rank+1 ∧ B.price s W r ≤ A.price s W r + d := by
  have hq : ∃ x ∈ P, x ∈ offered s W r y d ∧ x ∉ A.plane y := by
    by_contra! h0
    apply hn
    rw [← hg,generators]
    exact Submodule.span_le.mpr fun x hx => h0 x hx.1 hx.2
  obtain ⟨v,hv,ho,hne⟩ := hq
  obtain ⟨B,hb,hk,hc⟩ := add_direction hne ho
  refine ⟨B,?_,?_,hk,hc⟩
  · rw [hb]
    exact le_sup_left
  rw [hb]
  exact sup_le_sup le_rfl ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)

/-- The same linear bound per rank up to any intermediate rank k.
The hypotheses admit every ground field, even when all its points
have been used for samples. -/
theorem climb {A : Motion K I} (hg : inside s W r y P d = P) (hp : A.plane y ≤ P)
    (hl : A.rank ≤ k) (hr : k ≤ finrank K P) :
    ∃ B : Motion K I, A.plane y ≤ B.plane y ∧ B.plane y ≤ P ∧ B.rank = k ∧
      B.price s W r - (k:ℤ)*d ≤ A.price s W r - (A.rank:ℤ)*d := by
  rcases hl.eq_or_lt with he|he
  · exact ⟨A,le_rfl,hp,he,by rw [he]⟩
  have hn : ¬ P ≤ A.plane y := by
    intro h
    have ht := Submodule.finrank_mono h
    rw [A.rank_eq] at ht
    omega
  obtain ⟨B,hb,hw,hk,hc⟩ := pick_direction hg hn
  rw [sup_eq_right.mpr hp] at hw
  obtain ⟨C,hcl,hcr,hck,hcm⟩ := climb hg hw (by omega) hr
  refine ⟨C,hb.trans hcl,hcr,hck,?_⟩
  rw [hk,Nat.cast_succ,add_mul,one_mul] at hcm
  omega
termination_by k-A.rank
decreasing_by omega

end MathLab.Recovery

