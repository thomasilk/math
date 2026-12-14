module

public import MathLab.RecoverMachine

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {J : Type} [Fintype J] {M : Machine K I J} {y : K}

def outputs (M : Machine K I J) (y : K) (t : I → K) : I ⊕ J → K :=
  Sum.elim t fun j => ∑ i, (M j i).eval y * t i

def inputMap (M : Machine K I J) (y : K) : graph M y ≃ₗ[K] (I → K) where
  toFun x i := x.val (.inl i)
  invFun t := ⟨outputs M y t,fun _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    funext a
    cases a with
    | inl => rfl
    | inr j => exact (x.property j).symm
  right_inv _ := rfl

omit [Fintype J] in
theorem graph_dim (M : Machine K I J) (y : K) :
    finrank K (graph M y) = Fintype.card I := by
  rw [(inputMap M y).finrank_eq,finrank_pi]

abbrev Table (F I J : Type) := J → I → F

def observed (A : K → Table K I J) : Reports K (I ⊕ J) :=
  fun a => graph (fun j i => C (A a j i)) a

variable {A : K → Table K I J} {j : J} {i : I}

omit [Fintype J] in
theorem says_column :
    atPoint y (col M i) ∈ observed A y ↔ ∀ k, (M k i).eval y = A y k i := by
  rw [observed,in_graph]
  simp [col,apply_ite]

theorem says_row :
    atPoint y (checkRow M j) ∈ tests (observed A) y ↔
    ∀ u, (M j u).eval y = A y j u := by
  have eq (v : I ⊕ J → K) :
      (∑ a, atPoint y (checkRow M j) a * v a) =
      v (.inr j) - ∑ i, (M j i).eval y * v (.inl i) := by
    rw [Fintype.sum_sum_type]
    simp [checkRow,apply_ite,ite_mul,sub_eq_add_neg,add_comm]
  simp_rw [tests,mem_perp,observed,in_graph,eq,sub_eq_zero,eval_C]
  constructor
  · intro h i
    let w : I ⊕ J → K := Sum.elim (fun k => if i = k then 1 else 0) (fun k => A y k i)
    have hw : ∀ k, w (.inr k) = ∑ u, A y k u * w (.inl u) := by
      simp [w]
    simpa [w] using (h w hw).symm
  · intro h v hx
    simpa [h] using hx j

omit [Fintype J] in
theorem distinct_report (hd : (M j i).eval y ≠ A y j i) : observed A y ≠ graph M y := by
  intro he
  apply hd
  have hv : atPoint y (col M i) ∈ graph M y := by
    rw [in_graph]
    simp [col,apply_ite]
  exact says_column.mp (he.symm ▸ hv) j


variable {s : Finset K} {h u v : ℕ} {d : ℤ}

/-- Error counts are per input and per output channel, independently. -/
def columnLimit (s : Finset K) (A : K → Table K I J) (M : Machine K I J) (u : ℕ) : Prop :=
  ∀ i, (s.filter (fun y => ∃ j, (M j i).eval y ≠ A y j i)).card ≤ u

def rowLimit (s : Finset K) (A : K → Table K I J) (M : Machine K I J) (v : ℕ) : Prop :=
  ∀ j, (s.filter (fun y => ∃ i, (M j i).eval y ≠ A y j i)).card ≤ v

theorem decode_table (hm : ∀ j i, within (M j i) h)
    (hc : columnLimit s A M u) (hr : rowLimit s A M v)
    (hu : (u:ℤ) ≤ d) (hv : d + h + v < s.card) (y : K) :
    fiber s (observed A) (bias I J h) y d = graph M y := by
  apply recover_machine hm _ _ hu hv
  · simpa [bad, says_column, columnLimit] using hc
  · simpa [bad, says_row,rowLimit] using hr

/-- We can just search for the first level with the input rank. -/
theorem by_rank (hm : ∀ j i, within (M j i) h)
    (hc : columnLimit s A M u) (hr : rowLimit s A M v) (ht : u+h+v < s.card)
    {z : K} (he : finrank K (fiber s (observed A) (bias I J h) z d) = Fintype.card I)
    (y : K) : fiber s (observed A) (bias I J h) y d = graph M y := by
  apply decode
  · exact classification.mpr ⟨u,decode_table hm hc hr le_rfl (by omega) _⟩
  rw [uniform_rank s y z, graph_dim,he]

end MathLab.Recovery

