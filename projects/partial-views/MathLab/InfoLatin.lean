module

public import MathLab.InfoUniform

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

/-- Every row and every column has distinct entries. -/
structure Latin (op : A → A → A) : Prop where
  row : ∀ a, Injective (op a)
  col : ∀ b, Injective (fun a => op a b)

def table (op : A → A → A) : A × A → A := fun z => op z.1 z.2

omit [Fintype A] in
theorem Latin.keep_left {op : A → A → A} (l : Latin op) :
    Injective fun z : A × A => (table op z, z.1) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  obtain ⟨e, rfl⟩ := Prod.mk.inj h
  exact Prod.ext rfl (l.row x e)

omit [Fintype A] in
theorem Latin.keep_right {op : A → A → A} (l : Latin op) :
    Injective fun z : A × A => (table op z, z.2) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  obtain ⟨e, rfl⟩ := Prod.mk.inj h
  exact Prod.ext (l.col y e) rfl

namespace Law

/-- The law of the table entry at two independent letters of law p. -/
def mix (p : Law A) (op : A → A → A) := (p.prod p).map (table op)

theorem mix_map (p : Law A) (f : A → B) {op : A → A → A} {v : B → B → B}
    (h : ∀ a b, f (op a b) = v (f a) (f b)) :
    (p.mix op).map f = (p.map f).mix v := by
  rw [mix, mix, map_map, ← map_prod, map_map]
  exact congrArg (p.prod p).map (funext fun z => h z.1 z.2)

theorem H_double (p : Law A) {op : A → A → A} (l : Latin op) :
    p.H + p.H = (p.mix op).H + (p.prod p).cond Prod.fst (table op) := by
  rw [← H_prod, ← H_inj (p.prod p) l.keep_left, chain]
  rfl

theorem H_double' (p : Law A) {op : A → A → A} (l : Latin op) :
    p.H + p.H = (p.mix op).H + (p.prod p).cond Prod.snd (table op) := by
  rw [← H_prod, ← H_inj (p.prod p) l.keep_right, chain]
  rfl

theorem H_le_mix (p : Law A) {op : A → A → A} (l : Latin op) : p.H ≤ (p.mix op).H := by
  have k := (p.prod p).cond_le Prod.fst (table op)
  rw [fst_prod] at k
  linarith [p.H_double l]

/-- The two inputs are each independent of the entry. -/
structure Balanced (p : Law A) (op : A → A → A) : Prop where
  left : (p.prod p).map (fun z => (table op z, z.1)) = (p.mix op).prod p
  right : (p.prod p).map (fun z => (table op z, z.2)) = (p.mix op).prod p

theorem balanced_of_mix (p : Law A) {op : A → A → A} (l : Latin op)
    (h : (p.mix op).H ≤ p.H) : p.Balanced op := by
  have he := le_antisymm h (p.H_le_mix l)
  constructor
  · have e := p.H_double l
    rw [he] at e
    have k := (p.prod p).indep_of_eq Prod.fst (table op)
      (by rw [fst_prod]; exact (add_left_cancel e).symm)
    rwa [fst_prod] at k
  · have e := p.H_double' l
    rw [he] at e
    have k := (p.prod p).indep_of_eq Prod.snd (table op)
      (by rw [snd_prod]; exact (add_left_cancel e).symm)
    rwa [snd_prod] at k

variable {p : Law A} {op : A → A → A}

theorem Balanced.map (b : p.Balanced op) (f : A → B) {v : B → B → B}
    (h : ∀ x y, f (op x y) = v (f x) (f y)) : (p.map f).Balanced v := by
  constructor
  · have k := congrArg (fun q : Law (A × A) => q.map (Prod.map f f)) b.left
    rw [map_map, map_prod (p.mix _), mix_map p f h] at k
    rw [← map_prod p p f f, map_map, ← k]
    exact congrArg (p.prod p).map (funext fun z => Prod.ext (h z.1 z.2).symm rfl)
  · have k := congrArg (fun q : Law (A × A) => q.map (Prod.map f f)) b.right
    rw [map_map, map_prod (p.mix _), mix_map p f h] at k
    rw [← map_prod p p f f, map_map, ← k]
    exact congrArg (p.prod p).map (funext fun z => Prod.ext (h z.1 z.2).symm rfl)

theorem Balanced.masses (b : p.Balanced op) (l : Latin op)
    {x y : A} (hx : 0 < p x) (hy : 0 < p y) :
    p x = p.mix op (op x y) ∧ p y = p.mix op (op x y) := by
  have e := (p.prod p).map_inj l.keep_right (x,y)
  have e' := (p.prod p).map_inj l.keep_left (x,y)
  rw [b.right] at e
  rw [b.left] at e'
  exact ⟨mul_right_cancel₀ hy.ne' e.symm,
    mul_right_cancel₀ hx.ne' (by rw [mul_comm (p y)]; exact e'.symm)⟩

theorem Balanced.flat (b : p.Balanced op) (l : Latin op) : p.Flat := by
  intro x y hx hy
  obtain ⟨ex,ey⟩ := b.masses l hx hy
  exact ex.trans ey.symm

end Law

end MathLab.FiniteInfo

