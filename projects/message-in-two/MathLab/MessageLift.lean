module

public import MathLab.MessageRun

@[expose] public section
noncomputable section
namespace MathLab.LogCode.Residue
open Function ClosedTuples
variable {a b : ℕ → ℕ} {x y : ℕ → ℝ} {s t : ℝ} {m : ℕ}


def Abundant (m : ℕ) (a : ℕ → ℕ) (t : ℝ) : Prop :=
  ∃ g : (ℕ → Bool) → (ℕ → ℕ), Injective g ∧ ∀ c, Names (g c) t ∧ Carries m a (g c)

theorem lift_before {u : ℝ} (h0 : a 0 < m)
    (hu : Abundant m (fun i => a (i+1)) u) :
    Abundant m a (letter (a 0) u) := by
  obtain ⟨g,hg,h⟩ := hu
  refine ⟨put (a 0) ∘ g,(put_inj _).comp hg,fun c => ⟨(h c).1.before _,?_⟩⟩
  rintro (_|i)
  · exact Nat.mod_eq_of_lt h0
  · exact (h c).2 i

theorem many_aux (hm : 0 < m) (n : ℕ) (ha : ∀ i, a i < m) (hx : Fits a x)
    (ht : x 0 < t) (hb : (m:ℝ) ≤ 2^n * (t - x 0)) : Abundant m a t := by
  induction n generalizing a x t with
  | zero =>
    have h : x 0 + m ≤ t := by rw [pow_zero] at hb; linarith
    exact ⟨code m a x t,can_tell hm hx h,fun c =>
      ⟨⟨_,encodes hm hx h c,rfl⟩,decodes ha _ _ _⟩⟩
  | succ n ih =>
    let u := Real.exp t - (a 0 + 2 : ℝ)
    have h : 2 * (t-x 0) ≤ u - x 1 := by
      have hg := gain (hx.min 0) ht.le
      rw [hx.exp] at hg
      dsimp [u]
      linarith
    have hu : x 1 < u := by linarith
    have hh : (m:ℝ) ≤ 2^n * (u-x 1) := by
      rw [pow_succ,mul_assoc] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left h (by positivity))
    have hr := ih (fun i => ha (i+1)) (dropped hx) hu hh
    have hpre := lift_before (ha 0) hr
    have he : letter (a 0) u = t := by
      rw [letter,max_eq_left ((hx.pos 1).trans hu).le]
      dsimp [u]
      rw [sub_add_cancel,Real.log_exp]
    rwa [he] at hpre

theorem many (hm : 0 < m) (ha : ∀ i, a i < m) (hx : Names a s)
    (ht : s < t) : Abundant m a t := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((m:ℝ)/(t-x 0)) (show (1:ℝ) < 2 by norm_num)
  exact many_aux hm n ha hx ht ((div_lt_iff₀ (sub_pos.mpr ht)).mp hn).le

theorem lift_iff (hm : 0 < m) (ha : ∀ i, a i < m) (hx : Names a s) :
    (∃ b, Names b t ∧ Carries m a b) ↔ s ≤ t := by
  constructor
  · rintro ⟨b,hb,h⟩
    exact lower hx hb h
  · rintro h
    rcases h.eq_or_lt with rfl|hh
    · exact ⟨a,hx,fun n => Nat.mod_eq_of_lt (ha n)⟩
    · obtain ⟨g,_,hg⟩ := many hm ha hx hh
      exact ⟨_,hg (fun _ => false)⟩

end MathLab.LogCode.Residue

