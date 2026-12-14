module

public import MathLab.InfoCapacity

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

variable {R : I → Type} [∀ i, Fintype (R i)]

theorem Law.H_nonneg (p : Law A) : 0 ≤ p.H :=
  sum_nonneg fun a _ => Real.negMulLog_nonneg (p.nonneg a) (p.bound a)

theorem Law.cond_nonneg (p : Law A) (g : A → B) (h : A → C) :
    0 ≤ p.cond g h :=
  sum_nonneg fun _ _ => mul_nonneg ((p.map h).nonneg _) (Law.H_nonneg _)

variable {f : ∀ i, A → R i} {op : A → A → A} {v : ∀ i, R i → R i → R i}
    {x : A}

theorem Compatible.menu_square (k : Compatible f op v) (a : Menu f x) :
    Square op a.set := by
  rcases a with ⟨a,ha⟩
  change Square op a
  rcases ha with rfl | ⟨c,hc,rfl⟩
  · exact ⟨singleton_nonempty _, by simp [entries]⟩
  · exact k.block_square hc x

/-- Simultaneous domination of the entropy and all observations. -/
theorem Compatible.profile (k : Compatible f op v) (x : A) (p : Law A) :
    ∃ m : Law (Menu f x), p.H ≤ m.avg Menu.rate ∧
      ∀ i, m.avg (Menu.cost i) ≤ (p.map (f i)).H := by
  refine (k.rate_iff x p.H (b := fun i => (p.map (f i)).H) (fun i => Law.H_nonneg _)).mpr ?_
  intro c hc
  exact sub_le_iff_le_add.mp (k.block_best hc x p)

/-- The same simultaneous domination for a conditional law, including a
weighted mixture across its fibers. -/
theorem Compatible.conditional_profile (k : Compatible f op v) (x : A) (p : Law B)
    (h : B → C) (g : B → A) :
    ∃ m : Law (Menu f x), p.cond g h ≤ m.avg Menu.rate ∧
      ∀ i, m.avg (Menu.cost i) ≤ p.cond (f i ∘ g) h := by
  refine (k.rate_iff x (p.cond g h) (b := fun i => p.cond (f i ∘ g) h)
    (fun i => p.cond_nonneg _ _)).mpr ?_
  intro c hc
  apply sub_le_iff_le_add.mp
  change after c p h g (fun i => f i ∘ g) ≤ _
  rw [after_simple]
  exact average_bound _ _ _ (fun _ => k.block_best hc _ _)

variable {p q : Law A}

theorem Law.include_left (l : Latin op) (hp : Square op p.supp)
    (hx : x ∈ p.supp) (hx' : x ∈ q.supp) (he : (p.combine q op).H ≤ p.H) :
    q.supp ⊆ p.supp := by
  intro y hy
  have hv := (p.right_equal _ l he (Law.mem_supp.mp hx')).trans
    (p.right_equal _ l he (Law.mem_supp.mp hy)).symm
  have hr := congrArg Law.supp hv
  simp only [Law.supp_map] at hr
  have ha : p.supp.image (op x) = p.supp.image (fun w => op w y) :=
    (hp.row l hx).trans ((hp.col l hx).symm.trans hr)
  have hx' : op x y ∈ p.supp.image (op x) := ha.symm ▸ mem_image.mpr ⟨x,hx,rfl⟩
  obtain ⟨u,hu,hu'⟩ := mem_image.mp hx'
  rwa [← l.row x hu']

theorem Law.include_right (l : Latin op) (hq : Square op q.supp)
    (hx : x ∈ p.supp) (hx' : x ∈ q.supp) (he : (p.combine q op).H ≤ q.H) :
    p.supp ⊆ q.supp := by
  intro y hy
  have hv := (p.left_equal _ l he (Law.mem_supp.mp hx)).trans
    (p.left_equal _ l he (Law.mem_supp.mp hy)).symm
  have hr := congrArg Law.supp hv
  simp only [Law.supp_map] at hr
  have ha : q.supp.image (fun w => op w x) = q.supp.image (op y) :=
    (hq.col l hx').trans ((hq.row l hx').symm.trans hr)
  have hx' : op y x ∈ q.supp.image (fun w => op w x) := ha.symm ▸ mem_image.mpr ⟨x,hx',rfl⟩
  obtain ⟨u,hu,hu'⟩ := mem_image.mp hx'
  rwa [← l.col x hu']

end MathLab.FiniteInfo

