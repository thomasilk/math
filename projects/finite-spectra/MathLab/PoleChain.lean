import MathLab.PoleStrip

/-! Remove all occurrences of one zero, then repeat at the finitely many remaining points. This works even when the initial operator has a kernel. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def atLevel (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x y : H) (n : ℕ) : Prop :=
  ((add T φ y)^n) (x-y) = 0

def over (T : H →L[ℂ] H) (φ : H →L[ℂ] ℂ) (x y : H) : Prop :=
  Quasi (add T φ y) ∧ ∃ n : ℕ, atLevel T φ x y n

variable [CompleteSpace H]

/-- Pull a result back across a list of m occurrences of one zero. -/
theorem remove_many (h : Quasi T) {a : ℂ} {g : ℂ → ℂ}
    (hg : Continuous g) (he : ∀ z, det T φ x z = (z-a)^n * g z)
    (ih : ∀ u : H, ∀ b : ℂ, b ≠ 0 → (∀ z, det T φ u z = b * g z) →
      ∃ y : H, over T φ u y) : ∃ y : H, over T φ x y := by
  induction n generalizing x g with
  | zero =>
    exact ih x 1 one_ne_zero (by simpa only [pow_zero] using he)
  | succ n ind =>
    have hz : det T φ x a = 0 := by rw [he,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul]
    obtain ⟨v,u,s⟩ := strip h hz
    have hc : Continuous (fun z => (z-a)^n * (-a * g z)) := by fun_prop
    have hv : ∀ z, det T φ v z = (z-a)^n * (-a * g z) := by
      apply congrFun
      apply Continuous.ext_on (dense_compl_singleton a) (entire h _ _).continuous hc
      intro z hz'
      have hn : z - a ≠ 0 := sub_ne_zero.mpr (show z ≠ a from hz')
      have ht := he z
      rw [s.factor h,pow_succ] at ht
      change det T φ v z = _
      apply mul_left_cancel₀ hn
      have ha := s.nz
      field_simp at ht
      linear_combination -ht
    obtain ⟨y,hy,k,hk⟩ := ind (g:=fun z => -a*g z) (by fun_prop) hv (by
      intro w b hb hw
      apply ih w (b * -a) (mul_ne_zero hb (neg_ne_zero.mpr s.nz))
      exact fun z => by rw [hw,mul_assoc])
    exact ⟨y,hy,k+1,s.up y hk⟩

theorem finite_center (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H)
    (hf : (eig (add T φ x)).Finite) : ∃ y : H, over T φ x y := by
  classical
  suffices ∀ (s : Set ℂ), s.Finite → ∀ u : H, (∀ z, det T φ u z = 0 → z ∈ s) →
      ∃ y : H, over T φ u y by
    exact this _ ((finite_iff h).mp hf) x (fun _ hz => hz)
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro u hu
    exact ⟨u,(center_iff h).mpr (fun z hz => hu z hz),0,by simp [atLevel]⟩
  | @insert a s _ _ ih =>
    intro u hu
    have hn : det T φ u ≠ 0 := by
      intro hz
      have h0 := congrFun hz 0
      simp only [det_zero, Pi.zero_apply,one_ne_zero] at h0
    obtain ⟨m,g,hg,ha,he⟩ := remove_zero (entire h φ u) hn a
    refine remove_many h hg.continuous he ?_
    intro v b hb hv
    apply ih
    intro z hz
    rw [hv] at hz
    have hg0 := (mul_eq_zero.mp hz).resolve_left hb
    have hu' := hu z (by rw [he,hg0,mul_zero])
    exact (mem_insert_iff.mp hu').resolve_left (fun e => ha (e ▸ hg0))

end MathLab.Pole
