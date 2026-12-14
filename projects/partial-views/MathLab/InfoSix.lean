module

public import MathLab.InfoBase

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Six

/-- The six off-diagonal cells of a three by three table. -/
abbrev Edge := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
def row (e : Edge) := e.val.1
def col (e : Edge) := e.val.2

def letter (b e : Bool) : Edge :=
  if b then (if e then ⟨(0,1),by decide⟩ else ⟨(2,1),by decide⟩)
  else (if e then ⟨(1,0),by decide⟩ else ⟨(2,0),by decide⟩)

def column (b : Bool) : Fin 3 := if b then 1 else 0
def other (b : Bool) : Fin 3 := if b then 0 else 1

theorem letter_col (b e : Bool) : col (letter b e) = column b := by
  cases b <;> cases e <;> rfl

theorem letter_row (b e : Bool) : row (letter b e) = if e then other b else 2 := by
  cases b <;> cases e <;> rfl

theorem letter_inj : ∀ a b c d, letter a b = letter c d → a = c ∧ b = d := by decide

set_option maxHeartbeats 1500000 in
theorem single :
    ∀ s : Finset Edge, s.card^4 ≤ 2 * ((s.image row).card * (s.image col).card)^3 := by
  decide

set_option maxHeartbeats 1500000 in
theorem symmetric :
    ∀ a b : Edge, ∃ σ : Fin 3 → Fin 3, (∀ i j, σ i = σ j → i = j) ∧
      σ (row a) = row b ∧ σ (col a) = col b := by
  decide

variable {n : ℕ}
abbrev Source (n : ℕ) := (Fin n → Bool) × Option (Fin n)

def send (s : Source n) (j : Fin n) : Edge :=
  letter (s.1 j) (decide (s.2 = some j))

theorem injective : Injective (send (n := n)) := by
  rintro ⟨v,a⟩ ⟨w,b⟩ h
  have e := fun j => letter_inj _ _ _ _ (congrFun h j)
  apply Prod.ext
  · exact funext fun j => (e j).1
  · change a = b
    cases a <;> cases b
    · rfl
    · rename_i j
      simpa using (e j).2
    · rename_i j
      simpa using (e j).2
    · rename_i i j
      have h' := (e i).2
      simp only [decide_true, Option.some.injEq, eq_self, true_eq_decide_iff] at h'
      exact congrArg some h'.symm

def code (n : ℕ) : Finset (Fin n → Edge) := univ.image send

theorem size (n : ℕ) : (code n).card = 2^n * (n+1) := by
  rw [code, card_image_of_injective _ injective, card_univ]
  simp [Source]

def rs (w : Fin n → Edge) (j : Fin n) := row (w j)
def cs (w : Fin n → Edge) (j : Fin n) := col (w j)

theorem columns (n : ℕ) : ((code n).image cs).card ≤ 2^n := by
  let g := fun w : Fin n → Bool => fun j => column (w j)
  have h : (code n).image cs ⊆ univ.image g := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨x.1, mem_univ _, funext fun j => (letter_col _ _).symm⟩
  apply (card_le_card h).trans
  exact card_image_le.trans (by simp)

def exception : Option (Fin n × Bool) → Fin n → Fin 3
  | none => fun _ => 2
  | some (i,b) => fun j => if i = j then other b else 2

theorem rows (n : ℕ) : ((code n).image rs).card ≤ n*2+1 := by
  have h : (code n).image rs ⊆ univ.image exception := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨x,e⟩,_,rfl⟩ := mem_image.mp hw
    cases e with
    | none =>
      refine mem_image.mpr ⟨none, mem_univ _, funext fun j => ?_⟩
      simp [exception, rs, send, letter_row]
    | some i =>
      refine mem_image.mpr ⟨some (i,x i), mem_univ _, funext fun j => ?_⟩
      by_cases hij : i = j <;> simp [exception,rs,send,letter_row,hij]
  exact (card_le_card h).trans (card_image_le.trans (by simp))

theorem fails_at (n : ℕ) (h : 2^n * ((n*2+1) * 2^n)^3 < (2^n * (n+1))^4) :
    2^n * (((code n).image rs).card * ((code n).image cs).card)^3 < (code n).card^4 := by
  rw [size]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul (rows n) (columns n)) 3)) h

/-- The one-letter inequality for this transitive example fails on six
coordinates, even with the proposed constant raised to the sixth power. -/
theorem six :
    2^6 * (((code 6).image rs).card * ((code 6).image cs).card)^3 < (code 6).card^4 := by
  exact fails_at 6 (by norm_num)

end Six

end MathLab.FiniteInfo

