module

public import OutsideQuestions
public import MathLab.OuterDense

@[expose] public section
noncomputable section
namespace OutsideProof
open MathLab MathLab.Outer MathLab.ExpCycle MathLab.ClosedTuples MathLab.ElPaths
open Complex (exp)

theorem controlled (t : ℂ) : OutsideQuestions.controlled t ↔ t ∈ A := by
  constructor
  · rintro ⟨s,hs,hu,h⟩
    exact ⟨s,⟨hs,hu⟩,h⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs.finite,hs.output,h⟩

theorem ground : OutsideQuestions.L = L := by
  apply le_antisymm
  · apply sInf_le
    have ha : A ≤ L := le_iSup tower 0
    exact ⟨fun x h => ha ((controlled x).mp h),tower_complete⟩
  · apply le_sInf
    intro K h
    exact least_complete h.2 (fun x hx => h.1 x ((controlled x).mpr hx))

open Polynomial in
def witness {t a b : ℂ} {P : ℂ[X]} (h : OutsideQuestions.Equation t a b P) : Point t :=
  ⟨h.1,a,b,mem_algebraicClosure_iff.mpr h.2.1,mem_algebraicClosure_iff.mpr h.2.2.1,
    h.2.2.2.1,h.2.2.2.2.1,P,by
      have hh : P ∈ Polynomial.lifts (algebraMap Numbers ℂ) := by
        apply (Polynomial.lifts_iff_coeff_lifts P).mpr
        intro i
        exact ⟨⟨P.coeff i,mem_algebraicClosure_iff.mpr (h.2.2.2.2.2.1 i)⟩,rfl⟩
      obtain ⟨p,hp⟩ := hh
      exact ⟨p,hp⟩,
    h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2⟩

theorem unique : OutsideQuestions.Unique := by
  intro hd t a b c d P Q h g
  exact (witness h).unique_equation (witness g) hd

def index (i : OutsideQuestions.Solutions) : Outer.roots := by
  refine ⟨i.val,?_⟩
  obtain ⟨a,b,P,h⟩ := i.property
  exact ⟨witness h⟩

theorem lift {ι : Type} (hd : Discrepancy) (f : ι → Outer.roots) (hf : Function.Injective f) :
    AlgebraicIndependent OutsideQuestions.L (fun i : ι × Bool =>
      if i.2 then (f i.1).val else exp (f i.1).val) := by
  rw [ground]
  exact (Outer.all hd).comp (fun i : ι × Bool => (f i.1,i.2))
    (fun _ _ h => Prod.ext (hf (congrArg Prod.fst h))
      (congrArg (fun i : Outer.roots × Bool => i.2) h))

theorem family : OutsideQuestions.Family := by
  intro hd
  exact lift hd index (fun _ _ h => Subtype.ext (congrArg (fun j : Outer.roots => j.val) h))

theorem existence : OutsideQuestions.Existence :=
  fun _ _ hn hc => positive_power hn hc

theorem three : OutsideQuestions.Three := by
  intro hd x hx he
  rw [ground]
  let t : Outer.roots := ⟨x,Outer.three hx he⟩
  exact (Outer.all hd).comp (fun b => (t,b)) (fun _ _ h => congrArg Prod.snd h)

theorem array : OutsideQuestions.Array := by
  intro hd ι x n c hx hn hc ha he
  let z (i : ι) : Levels := ⟨c i,hc i,mem_algebraicClosure_iff.mpr (ha i)⟩
  let f (i : ι) : Outer.roots :=
    ⟨x i, sum_root (hn i) (Complex.ofReal_ne_zero.mpr (hx i).ne') (z i).property.2
      (level_ne _) (lift_level (he i))⟩
  constructor
  · intro h i j hij
    have h1 : n i = n j := congrArg Prod.fst hij
    have h2 : c i = c j := congrArg Prod.snd hij
    have hh : x i = x j := (positive_power (hn i) (hc i)).unique
      ⟨hx i,he i⟩ ⟨hx j,by rw [h1,h2]; exact he j⟩
    have hv : (i,true) = (j,true) := h.injective (congrArg Complex.ofReal hh)
    exact congrArg Prod.fst hv
  · intro h
    apply lift hd f
    intro i j hij
    have hv : (x i : ℂ) = (x j : ℂ) := congrArg Subtype.val hij
    have g := lift_level (n := n j) (he j)
    rw [← hv] at g
    obtain ⟨hu,hs⟩ := distinguish_levels hd (hn i) (hn j) (c := z i) (d := z j)
      (Complex.ofReal_ne_zero.mpr (hx i).ne') (lift_level (he i)) g
    exact h (Prod.ext hu (congrArg Subtype.val hs))

theorem dense : OutsideQuestions.Dense := by
  intro n u v hn hu huv
  obtain ⟨c,hc,h⟩ := Outer.dense (n-2) hu huv
  let i : Address := (n-2,c)
  refine ⟨entry i,c.val,hc,h,c.property.1,mem_algebraicClosure_iff.mp c.property.2,?_⟩
  have hh := (entry_spec i).2
  rwa [show i.1 + 2 = n from Nat.sub_add_cancel hn] at hh

theorem limit : OutsideQuestions.Limit := by
  intro x h
  have e : x = Outer.seq := by
    funext n
    exact (positive_power (Nat.le_add_left 2 n) (show (2:ℝ) < 3 by norm_num)).unique (h n) (seq_spec n)
  rw [e]
  exact ⟨seq_strict,seq_limit⟩

#print axioms ground
#print axioms unique
#print axioms family
#print axioms existence
#print axioms three
#print axioms array
#print axioms dense
#print axioms limit
#print axioms MathLab.Outer.logistic
#print axioms MathLab.Outer.Point.outside_L
#print axioms MathLab.Outer.Point.readings
#print axioms MathLab.Outer.Point.unique_new
#print axioms MathLab.Outer.Point.unique_equation
#print axioms MathLab.Outer.family
#print axioms MathLab.Outer.all
#print axioms MathLab.Outer.array

end OutsideProof
