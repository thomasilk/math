module

public import MathLab.MessageEliminate

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


/-- An admissible encoding of a particular message at the fixed target 2. -/
def Admits (m B : ℕ) (a b : ℕ → ℕ) : Prop :=
  Names b 2 ∧ Carries m a b ∧ ∀ n, b n ≤ B

/-- Every message can be encoded when all future symbols are available. -/
def Unlimited (m B : ℕ) : Prop :=
  ∀ a : ℕ → ℕ, (∀ i, a i < m) → ∃ b, Admits m B a b

/-- With delay k, digit n only sees message symbols 0 through n+k, inclusive.
The quantifier over the encoder comes before the choice of a message. -/
def Delay (m B k : ℕ) : Prop :=
  ∃ f : (ℕ → ℕ) → (ℕ → ℕ),
   (∀ a, (∀ i, a i < m) → Admits m B a (f a)) ∧
   ∀ a c : ℕ → ℕ, (∀ i, a i < m) → (∀ i, c i < m) →
     ∀ n, (∀ i, i ≤ n+k → a i = c i) → f a n = f c n

variable {k k' B B' : ℕ}

theorem Delay.unlimited (h : Delay m B k) : Unlimited m B := by
  obtain ⟨f,hf,_⟩ := h
  exact fun a ha => ⟨_,hf a ha⟩

theorem Admits.mono (h : Admits m B a b) (hb : B ≤ B') : Admits m B' a b :=
  ⟨h.1,h.2.1,fun i => (h.2.2 i).trans hb⟩

theorem Unlimited.mono (h : Unlimited m B) (hb : B ≤ B') : Unlimited m B' := by
  intro a ha
  obtain ⟨b,hb'⟩ := h a ha
  exact ⟨b,hb'.mono hb⟩

theorem Delay.mono (h : Delay m B k) (hb : B ≤ B') (hk : k ≤ k') : Delay m B' k' := by
  obtain ⟨f,hf,hg⟩ := h
  exact ⟨f,fun a ha => (hf a ha).mono hb,fun a c ha hc n hn =>
    hg a c ha hc n (fun i hi => hn i (by omega))⟩

/-- The residue of B+1-m has no representative in the last m-1 positions. -/
theorem at_most {d : ℕ} (hd : d ≤ B) (he : d%m = (B+1-m)%m) : d ≤ B+1-m := by
  let e := B+1-m
  have h1 := Nat.mod_add_div d m
  have h2 := Nat.mod_add_div e m
  change d%m = e%m at he
  rcases le_or_gt (d/m) (e/m) with h|h
  · change d ≤ e
    have := Nat.mul_le_mul_left m h
    omega
  · have hv := Nat.mul_le_mul_left m (Nat.succ_le_iff.mpr h)
    rw [Nat.mul_succ] at hv
    omega

theorem suffix (hx : Fits b x) (i : ℕ) : Fits (fun j => b (i+j)) (fun j => x (i+j)) := by
  obtain ⟨M,hM⟩ := hx.bound
  exact ⟨⟨M,fun j => hM _⟩,fun j => hx.read _⟩

theorem agree {c : ℕ → ℕ} (hx : Fits b x) (hy : Fits c y) (h0 : x 0 = y 0) (n : ℕ)
    (h : ∀ i, i < n → b i = c i) : x n = y n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have he := hx.exp n
    rw [h n (by omega),ih (fun i hi => h i (by omega)),hy.exp] at he
    exact (add_right_cancel he).symm

end MathLab.LogCode.Residue

