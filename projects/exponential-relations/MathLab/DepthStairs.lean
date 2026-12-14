module

public import MathLab.DepthUnion

@[expose] public section

noncomputable section
namespace MathLab.ElPaths
open Module Complex ExpCycle ClosedTuples



variable {x y : ℂ}

/-- First come all the exponentials, then the logarithms. Within a round
both operate only on the previous round. -/
def stair (n : ℕ) := if n%2 = 0 then rounds (n/2) else half (n/2)

theorem even_stair (n : ℕ) : stair (2*n) = rounds n := by
  rw [stair,ite_eq_left (by omega),show 2*n/2=n by omega]

theorem odd_stair (n : ℕ) : stair (2*n+1) = half n := by
  rw [stair,ite_eq_right (by omega),show (2*n+1)/2=n by omega]

theorem base_stair : stair 0 = Numbers := rfl

theorem form (n : ℕ) : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩

theorem stair_mono : Monotone stair := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨k,rfl|rfl⟩ := form n
  · rw [even_stair,odd_stair]
    exact lower k
  · rw [odd_stair,show 2*k+1+1=2*(k+1) by omega,even_stair]
    exact upper k

theorem stair_full (n : ℕ) : Full (stair n) := by
  obtain ⟨k,rfl|rfl⟩ := form n
  · rw [even_stair]
    exact rounds_full k
  · rw [odd_stair]
    exact fun _ h => stage_closed h

variable (hd : Discrepancy)
include hd

theorem bottom (e : Edge x y) (hx : x ∈ stair 0) (hy : y ∈ stair 0) : False := by
  have he := ((stair_full 0).follow e).mpr hy
  have h := (numbers_rigid.domain hd x).mpr ⟨hx,he⟩
  exact e.source h

theorem in_half {n : ℕ} (e : Edge x y) (hx : x ∈ half n) (hy : y ∈ half n) :
    x ∈ rounds n := by
  obtain ⟨M,hr⟩ := rounds_rigid n
  have hf : Full (half n) := fun _ h => stage_closed h
  exact (hr.rise.domain hd x).mpr ⟨hx,(hf.follow e).mpr hy⟩

theorem in_round {n : ℕ} (e : Edge x y) (hx : x ∈ rounds (n+1)) (hy : y ∈ rounds (n+1)) :
    y ∈ half n := by
  obtain ⟨M,hr⟩ := rounds_rigid n
  have hh := (hr.expand.domain hd x).mpr ⟨hx,((rounds_full (n+1)).follow e).mpr hy⟩
  have hf : Full (half n) := fun _ h => stage_closed h
  exact (hf.follow e).mp (exp_input hh)

/-- At each step an edge that stays inside has a prescribed endpoint in
the previous step. The prescribed end alternates with parity. -/
theorem descent (n : ℕ) :
    (∀ x y, Edge x y → x ∈ stair (n+1) → y ∈ stair (n+1) → x ∈ stair n) ∨
    (∀ x y, Edge x y → x ∈ stair (n+1) → y ∈ stair (n+1) → y ∈ stair n) := by
  obtain ⟨k,rfl|rfl⟩ := form n
  · rw [odd_stair,even_stair]
    exact Or.inl (fun _ _ => in_half hd)
  · rw [odd_stair,show 2*k+1+1=2*(k+1) by omega,even_stair]
    exact Or.inr (fun _ _ => in_round hd)

end MathLab.ElPaths

