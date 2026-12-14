module

public import MathLab.RecoverSpectrum
public import MathLab.RecoverFive

@[expose] public section
noncomputable section
namespace MathLab.Recovery
open Function Finset Polynomial Module
open scoped Classical
variable {K I : Type} [Field K] [Fintype I]


omit [Fintype I] in
theorem force_after (s : Finset K) (W : Reports K I) (r : I → ℤ) (m : ℕ)
    (P : Space K I) {y : K} {t : Finset K} (h : ∀ a, a ∈ t ↔ a ≠ y ∧ a ∈ s) :
    forced s W r m y P = area t W r m y P + if y ∈ s then (missing P (W y):ℤ) else 0 := by
  have he : s.erase y = t := by ext a; rw [mem_erase,h]
  rw [forced,he]

omit [Fintype I] in
theorem missing_bot (P : Space K I) : missing P ⊥ = finrank K P := by
  rw [missing, inf_bot_eq, finrank_bot, Nat.sub_zero]

namespace Two

theorem count (s : Finset ℚ) (i : Fin 2) (T : ℚ → Finset (Fin 2)) :
    misses s T i = s.filter (fun a => i ∉ T a) := by ext; simp [misses]


def sites : Finset ℚ := {0,1}
def keep (x : ℚ) : Finset (Fin 2) := if x = 0 then {0} else {1}
def reports := axisData ℚ keep
def diagonalLine : Space ℚ (Fin 2) := Submodule.span ℚ {fun _ => 1}

theorem dim_line : finrank ℚ diagonalLine = 1 :=
  finrank_span_singleton (show (fun _ : Fin 2 => (1:ℚ)) ≠ 0 by
    intro h; exact one_ne_zero (congrFun h 0))

theorem absent (a : ℚ) : missing diagonalLine (reports a) = 1 := by
  have h : ¬ diagonalLine ≤ reports a := by
    intro hx
    have hc := hx (Submodule.subset_span (Set.mem_singleton (fun _ : Fin 2 => (1:ℚ))))
    by_cases he : a = 0
    · exact one_ne_zero (hc 1 (by simp [keep,he]))
    exact one_ne_zero (hc 0 (by simp [keep,he]))
  have he := missing_le diagonalLine (reports a)
  rw [dim_line] at he
  rw [← missing_zero] at h
  omega

theorem raw_zero (y : ℚ) : fiber sites reports 0 y 0 = ⊥ := by
  rw [reports,diagonal]
  simp_rw [count]
  rw [Submodule.eq_bot_iff]
  intro x hx
  funext i
  exact hx i ((show ∀ i, i ∉ univ.filter (fun k =>
    ((sites.filter (fun a => k ∉ keep a)).card:ℤ) ≤ (0:ℤ)+(0:Fin 2 → ℤ) k) by decide) i)

theorem raw_one (y : ℚ) : fiber sites reports 0 y 1 = ⊤ := by
  rw [reports,diagonal]
  simp_rw [count]
  rw [Submodule.eq_top_iff']
  intro x i hi
  exact False.elim (hi ((show ∀ i, i ∈ univ.filter (fun k =>
    ((sites.filter (fun a => k ∉ keep a)).card:ℤ) ≤ (1:ℤ)+(0:Fin 2 → ℤ) k) by decide) i))

theorem left_out : fiber {1} reports 0 0 0 = reports 1 := by
  rw [reports,diagonal]
  simp_rw [count]
  exact congrArg (axes ℚ) (show (univ.filter (fun i =>
      (((( {1} : Finset ℚ)).filter (fun a => i ∉ keep a)).card:ℤ) ≤ (0:ℤ)+(0:Fin 2 → ℤ) i)) = keep 1 by decide)

theorem prices :
    forced sites reports 0 0 0 diagonalLine = 2 ∧
    forced sites reports 0 0 2 diagonalLine = 1 := by
  constructor
  · rw [force_after _ _ _ _ _ (y := (0:ℚ)) (t := {1}) (by intro a; simp [sites]; grind),ite_eq_left (show (0:ℚ) ∈ sites by decide),area,
        show width ({1} : Finset ℚ) 0 = 1 by decide,sum_range_one]
    rw [show ((0:ℕ):ℤ)-(↑(0:ℕ):ℤ) = 0 by decide,left_out,absent,absent]
    simp
  rw [force_after _ _ _ _ _ (y := (2:ℚ)) (t := sites) (by intro a; simp [sites]; grind),ite_eq_right (show (2:ℚ) ∉ sites by decide),
    area,show width sites 0 = 1+1 by decide,sum_range_succ,sum_range_one]
  rw [show ((0:ℕ):ℤ)-(↑(0:ℕ):ℤ) = 0 by decide,
    show ((1:ℕ):ℤ)-(↑(0:ℕ):ℤ) = 1 by decide,raw_zero,raw_one]
  rw [missing_bot,missing_zero.mpr le_top,dim_line]; decide

end Two

end MathLab.Recovery


