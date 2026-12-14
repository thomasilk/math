module

public import MathLab.InfoJoint
public import MathLab.InfoCross

@[expose] public section
noncomputable section
namespace MathLab.FiniteInfo
open Function Finset
open scoped Classical
variable {A B C D E I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype I]

namespace Law

theorem map_pos (p : Law A) (f : A → B) (b : B) :
    0 < p.map f b ↔ ∃ x, f x = b ∧ 0 < p x := by
  constructor
  · intro h
    by_contra! k
    have : p.map f b ≤ 0 := by
      rw [map_apply]
      exact sum_nonpos fun a _ => by split <;> simp_all
    exact h.not_ge this
  · rintro ⟨x, rfl, h⟩
    exact h.trans_le (p.mass_le f x)

theorem posterior_pos (p : Law A) (f : A → B) (g : A → C) {b : B}
    (hb : 0 < p.map f b) (c : C) :
    0 < (p.given f b).map g c ↔ ∃ x, f x = b ∧ g x = c ∧ 0 < p x := by
  rw [← mul_pos_iff_of_pos_left hb, ← joint_mass, map_pos]
  simp [and_assoc]

theorem given_pos_of (p : Law A) (f : A → B) (g : A → C) (x : A)
    (h : 0 < p x) : 0 < (p.given f (f x)).map g (g x) :=
  (p.posterior_pos f g (h.trans_le (p.mass_le f x)) (g x)).mpr ⟨x, rfl, rfl, h⟩

def forecast (p : Law A) (g : A → C) (f : A → B) (q : B → Law C) : ℝ :=
  ∑ b, (p.map f) b * (((p.given f b).map g).cross (q b))

theorem forecast_eq (p : Law A) (g : A → C) (f : A → B) (q : B → Law C) :
    p.forecast g f q = -∑ x, p x * Real.log (q (f x) (g x)) := by
  simp only [forecast, cross, mul_neg, sum_neg_distrib]
  rw [total_push p f g (fun b c => Real.log (q b c))]

theorem cond_term_le (p : Law A) (g : A → C) (f : A → B)
    (q : B → Law C) (hq : ∀ x, 0 < p x → 0 < q (f x) (g x)) (b : B) :
    p.map f b * ((p.given f b).map g).H ≤
      p.map f b * (((p.given f b).map g).cross (q b)) := by
  rcases ((p.map f).nonneg b).eq_or_lt with h | h
  · simp [← h]
  refine mul_le_mul_of_nonneg_left (H_le_cross _ _ ?_) h.le
  intro c hc
  obtain ⟨x, rfl, rfl, hx⟩ := (p.posterior_pos f g h c).mp hc
  exact hq x hx

theorem cond_le_forecast (p : Law A) (g : A → C) (f : A → B)
    (q : B → Law C) (hq : ∀ x, 0 < p x → 0 < q (f x) (g x)) :
    p.cond g f ≤ p.forecast g f q := sum_le_sum fun b _ => p.cond_term_le g f q hq b

/-- Forgetting information in the conditioning variable can only raise the entropy. -/
theorem cond_le_coarse (p : Law A) (g : A → C) (f : A → B) (k : B → D) :
    p.cond g f ≤ p.cond g (k ∘ f) := by
  have h := p.cond_le_forecast g f (fun b => (p.given (k ∘ f) (k b)).map g)
    (p.given_pos_of (k ∘ f) g)
  rw [forecast_eq] at h
  rw [cond_eq p g (k ∘ f)]
  exact h

theorem forecast_const (p : Law A) (g : A → C) (f : A → B) :
    p.forecast g f (fun _ => p.map g) = (p.map g).H := by
  rw [forecast_eq, H_eq, p.push g (fun c => Real.log (p.map g c))]

theorem cond_le (p : Law A) (g : A → C) (f : A → B) :
    p.cond g f ≤ (p.map g).H := by
  rw [← forecast_const p g f]
  exact p.cond_le_forecast g f _ fun x hx => hx.trans_le (p.mass_le g x)

theorem indep_of_eq (p : Law A) (g : A → C) (f : A → B)
    (h : p.cond g f = (p.map g).H) :
    p.map (fun x => (f x, g x)) = (p.map f).prod (p.map g) := by
  rw [← forecast_const p g f, cond, forecast] at h
  have he := (sum_eq_sum_iff_of_le (s := univ)
    (fun b _ => p.cond_term_le g f (fun _ => p.map g)
      (fun x hx => hx.trans_le (p.mass_le g x)) b)).mp h
  ext ⟨b, c⟩
  rw [joint_mass, prod_apply]
  rcases ((p.map f).nonneg b).eq_or_lt with hb | hb
  · simp [← hb]
  have heq := mul_left_cancel₀ hb.ne' (he b (mem_univ b))
  have hs : ∀ c, 0 < (p.given f b).map g c → 0 < p.map g c := by
    intro d hd
    obtain ⟨x, _, rfl, hx⟩ := (p.posterior_pos f g hb d).mp hd
    exact hx.trans_le (p.mass_le g x)
  rw [eq_of_H_eq_cross _ _ hs heq]

theorem cond_map (p : Law A) (w : A → D) (g : D → C) (f : D → B) :
    (p.map w).cond g f = p.cond (g ∘ w) (f ∘ w) := by
  have h := ((p.map w).chain f g).symm
  rw [map_map, map_map] at h
  exact add_left_cancel (h.trans (p.chain (f ∘ w) (g ∘ w)))

end Law

end MathLab.FiniteInfo

