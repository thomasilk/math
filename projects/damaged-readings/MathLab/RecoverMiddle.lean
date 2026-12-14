module

public import MathLab.RecoverContract

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]

variable {n p k : ℕ} {s : Finset K} {y : K} {d : ℤ} {V : Space K I}

theorem after (a : ℕ → ℕ) (h : Monotone a) (hh : p+k ≤ n) :
    k*a p ≤ ∑ i ∈ range n, a i := by
  calc
    _ = ∑ _i ∈ range k, a p := by simp
    _ ≤ ∑ i ∈ range k, a (p+i) := sum_le_sum fun i _ => h (Nat.le_add_right p i)
    _ ≤ ∑ i ∈ range (p+k), a i := by rw [sum_range_add]; exact Nat.le_add_left _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun _ _ _ => Nat.zero_le _)

theorem before (a : ℕ → ℕ) (h : Antitone a) (hk : k ≤ p+1) (hn : k ≤ n) :
    k*a p ≤ ∑ i ∈ range n, a i := by
  calc
    _ = ∑ _i ∈ range k, a p := by simp
    _ ≤ ∑ i ∈ range k, a i := sum_le_sum fun i hi => h (by have := mem_range.mp hi; omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => Nat.zero_le _)

/-- Each direction of the error persists on a whole side of the cut. -/
theorem persistence {A : ℕ → Space K I} (h : Monotone A) (V : Space K I)
    (hl : k ≤ p+1) (hr : p+k ≤ n) :
    k * distance (A p) V ≤ ∑ i ∈ range n, distance (A i) V := by
  have hf : Monotone (fun i => missing (A i) V) :=
    fun _ _ he => missing_mono V (h he)
  have hg : Antitone (fun i => missing V (A i)) :=
    fun _ _ he => missing_anti V (h he)
  simp only [distance,sum_add_distrib,Nat.mul_add]
  exact Nat.add_le_add (after _ hf hr) (before _ hg hl (by omega))

omit [Fintype I] in
theorem constant_le (s : Finset K) (V : Space K I) (y : K) (hd : 0 ≤ d) :
    V ≤ fiber s (fun _ => V) 0 y d := by
  refine le_sup_of_le_left ?_
  intro x hx
  refine mem_window.mpr ⟨fun i => C (x i),fun i => Or.inr ?_,?_,?_⟩
  · simpa using hd
  · intro a _
    simpa only [show atPoint a (fun i => C (x i)) = x from funext fun i => eval_C] using hx
  · exact funext fun i => eval_C

theorem constant_eq (s : Finset K) (V : Space K I) (y : K) (h : 0 ≤ d)
    (hd : d < s.card) : fiber s (fun _ => V) 0 y d = V := by
  refine le_antisymm ?_ (constant_le s V y h)
  have hs := fiber_sound (W := fun _ => V) (r := 0) (y := y) (d := d)
    (e := 0) (s := s) (by omega)
  rw [neg_zero] at hs
  have hh := (constant_le s (perp V) y (le_refl (0:ℤ))).trans hs
  simpa only [perp_perp] using perp_anti hh

theorem local_bound (s : Finset K) (y : K) (W : Reports K I) (V : Space K I)
    (hl : k ≤ p+1) (hr : p+k ≤ s.card) :
    k * distance (fiber s W 0 y p) V ≤ ∑ a ∈ s, distance (W a) V := by
  have hc := contract (r := 0) (m := 0) (by intro i; simp) s y W (fun _ => V)
  let A := fun i : ℕ => fiber s W 0 y i
  have ha : Monotone A := fun i j h => fiber_mono s W 0 y (Int.ofNat_le.mpr h)
  apply (persistence ha V hl hr).trans
  refine le_trans (le_of_eq ?_) hc
  rw [show width s 0 = s.card by simp [width]]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_zero,sub_zero,constant_eq]
  · omega
  · have := mem_range.mp hi
    omega

theorem middle (s : Finset K) (y : K) (W : Reports K I) (V : Space K I) :
    s.card * distance (fiber s W 0 y (↑(s.card/2))) V ≤
      2 * ∑ a ∈ s, distance (W a) V := by
  let k := s.card - (s.card / 2)
  have hh : s.card ≤ 2*k := by unfold k; omega
  have hw := local_bound (k := k) (p := s.card/2) s y W V (by unfold k; omega) (by unfold k; omega)
  exact (Nat.mul_le_mul_right _ hh).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hw)

end MathLab.Recovery


