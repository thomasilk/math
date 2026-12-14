module

public import MathLab.InfoProfile
public import MathLab.InfoShift

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}
    {x : A}

def Menu.squareRate (a : Menu f x) : ℝ := a.rate ^ 2

/-- Replace two incomparable menu entries by two mixtures. The combined
reward cannot fall, no observer pays more, and the second moment rises. -/
theorem Compatible.spread (k : Compatible f op v) (a b : Menu f x)
    (ha : ¬a.set ⊆ b.set) (hb : ¬b.set ⊆ a.set) :
    ∃ m r : Law (Menu f x),
      a.rate + b.rate ≤ m.avg Menu.rate + r.avg Menu.rate ∧
      (∀ i, m.avg (Menu.cost i) + r.avg (Menu.cost i) ≤ Menu.cost i a + Menu.cost i b) ∧
      a.squareRate + b.squareRate < m.avg Menu.squareRate + r.avg Menu.squareRate := by
  let p := Law.uniform a.set (k.menu_square a).ne
  let q := Law.uniform b.set (k.menu_square b).ne
  have hs : p.supp = a.set := Law.supp_uniform _ _
  have ht : q.supp = b.set := Law.supp_uniform _ _
  have hx : x ∈ p.supp := hs.symm ▸ k.menu_ne a
  have hy : x ∈ q.supp := ht.symm ▸ k.menu_ne b
  have hp : p.H = a.rate := Law.H_uniform _ _
  have hq : q.H = b.rate := Law.H_uniform _ _
  have hu : p.H < (p.combine q op).H := by
    by_contra! h
    have e := Law.include_left k.letters (by rw [hs]; exact k.menu_square a) hx hy h
    exact hb (by rwa [ht,hs] at e)
  have hw : q.H < (p.combine q op).H := by
    by_contra! h
    have e := Law.include_right k.letters (by rw [ht]; exact k.menu_square b) hx hy h
    exact ha (by rwa [hs,ht] at e)
  obtain ⟨m,hm,mc⟩ := k.profile x (p.combine q op)
  obtain ⟨r,hr,rc⟩ := k.conditional_profile x (p.prod q) (table op) Prod.snd
  have he : a.rate + b.rate ≤ m.avg Menu.rate + r.avg Menu.rate := by
    rw [← hp, ← hq, p.H_pair_right q k.letters]
    exact add_le_add hm hr
  refine ⟨m,r, he, fun i => ?_, ?_⟩
  · have h := p.single_price q (f i) (k.symbols i) (k.hom i) (c := 1) zero_le_one le_rfl
    simp only [one_mul] at h
    refine (add_le_add (mc i) (rc i)).trans (h.trans (add_le_add ?_ ?_))
    · exact ((p.map (f i)).H_le_log).trans_eq (by rw [Law.supp_map, hs]; rfl)
    · exact ((q.map (f i)).H_le_log).trans_eq (by rw [Law.supp_map, ht]; rfl)
  · rw [hp] at hu
    rw [hq] at hw
    exact (spread_square (k.rate_nonneg a) (k.rate_nonneg b) (hu.trans_le hm)
      (hw.trans_le hm) he).trans_le (add_le_add (m.avg_square _) (r.avg_square _))

def Menu.Nested (p : Law (Menu f x)) : Prop :=
  ∀ a ∈ p.supp, ∀ b ∈ p.supp, a.set ⊆ b.set ∨ b.set ⊆ a.set

theorem Compatible.nest (k : Compatible f op v) (x : A) (z : ℝ) (b : I → ℝ)
    (h : ∃ p : Law (Menu f x), z ≤ p.avg Menu.rate ∧ Menu.feasible b p) :
    ∃ p : Law (Menu f x), z ≤ p.avg Menu.rate ∧ Menu.feasible b p ∧ Menu.Nested p := by
  have hc : IsClosed {p : Law (Menu f x) | Menu.feasible b p} := by
    rw [show {p : Law (Menu f x) | Menu.feasible b p} =
        ⋂ i, {p : Law (Menu f x) | p.avg (Menu.cost i) ≤ b i} from by
          ext; simp [Menu.feasible]]
    exact isClosed_iInter fun i => isClosed_le (Law.continuous_avg _) continuous_const
  have hd := Law.simplex.of_isClosed_subset hc (Set.subset_univ _)
  have he := hd.inter_right (isClosed_le (continuous_const (y := z)) (Law.continuous_avg Menu.rate))
  obtain ⟨p₀,h₀,h₁⟩ := h
  obtain ⟨p,⟨hp,hz⟩,hm⟩ := he.exists_isMaxOn
    ⟨p₀,h₁,h₀⟩ (Law.continuous_avg Menu.squareRate).continuousOn
  refine ⟨p,hz,hp,?_⟩
  intro a ha c hc'
  by_contra! hn
  have hne : a ≠ c := by rintro rfl; exact hn.1 (Subset.refl _)
  obtain ⟨u,w,hr,hcost,hs⟩ := k.spread a c hn.1 hn.2
  obtain ⟨q,t,ht,hq⟩ := p.shift u w a c hne (Law.mem_supp.mp ha) (Law.mem_supp.mp hc')
  have hqf : Menu.feasible b q := by
    intro i
    rw [hq]
    exact le_trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (hcost i)))) (hp i)
  have hqr : z ≤ q.avg Menu.rate := by
    rw [hq]
    exact le_trans hz (le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr hr)))
  have hm' : q.avg Menu.squareRate ≤ p.avg Menu.squareRate := hm ⟨hqf,hqr⟩
  rw [hq] at hm'
  exact (lt_add_of_pos_right _ (mul_pos ht (sub_pos.mpr hs))).not_ge hm'

end MathLab.FiniteInfo

