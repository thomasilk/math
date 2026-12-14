import MathLab.PoleList
import MathLab.PoleSpectrum

/-! Exact finite spectral assignment including all repetitions. Holding the center fixed, the location of the requested eigenvalues is unrestricted. -/
noncomputable section
namespace MathLab.Pole
open Complex Topology Set Filter Metric Polynomial

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {T S : H →L[ℂ] H} {φ : H →L[ℂ] ℂ} {x y u v : H} {k n : ℕ}

def realizes (S : H →L[ℂ] H) (L : Multiset ℂ) : Prop :=
  ∀ b : ℂ, b ≠ 0 →
    (b ∈ spectrum ℂ S ↔ b ∈ L) ∧ (b ∈ eig S ↔ b ∈ L) ∧
    ∀ n : ℕ, FiniteDimensional ℂ (null (off S b) n) ∧
      Module.finrank ℂ (null (off S b) n) = min n (L.count b)

variable [CompleteSpace H] {p : ℂ[X]} {L : Multiset ℂ}

theorem list_from (h : Quasi T) (hp : assigned T φ x y p)
    (he : ∀ b : ℂ, b ≠ 0 → rootMultiplicity b⁻¹ p = L.count b) :
    realizes (add T φ x) L := by
  have hn := norm_ne (p:=p) (by simpa only [det_zero,one_mul] using (hp.2 0).symm)
  intro b hb
  have hm : b ∈ eig (add T φ x) ↔ b ∈ L := by
    rw [eigen_iff h,hp.2,mul_eq_zero,
      or_iff_right ((center_iff h).mp hp.1.1 _),← IsRoot.def,
      ← rootMultiplicity_pos hn, he _ hb, Multiset.count_pos]
  refine ⟨(spectrum_iff h hb).trans hm,hm,fun n => ⟨?_,?_⟩⟩
  · rw [off_add]
    exact finite_null (off_inj h hb) φ x n
  · rw [dimensions h hp.1.1 hp.2 hb,he b hb]

theorem index_iff (h : Quasi T) (hL : (0:ℂ) ∉ L) :
    assigned T φ x y (index L) ↔ over T φ x y ∧ realizes (add T φ x) L := by
  constructor
  · intro hp
    exact ⟨hp.1,list_from h hp (fun b _ => index_mult L hL b)⟩
  rintro ⟨ho,hr⟩
  obtain ⟨p,hp,_⟩ := exists_poly h ho
  have he : p = index L := by
    refine norm_ext (by simpa only [det_zero,one_mul] using (hp.2 0).symm) (index_zero L) ?_
    intro b hb
    let n := max (rootMultiplicity b⁻¹ p) (L.count b)
    have hu := ((hr b hb).2.2 n).2
    rw [dimensions h ho.1 hp.2 hb,min_eq_right (le_max_left _ _),
      min_eq_right (le_max_right _ _)] at hu
    exact hu.trans (index_mult L hL b).symm
  exact he ▸ hp

theorem finite_list (h : Quasi T) (φ : H →L[ℂ] ℂ) (x : H) :
    (spectrum ℂ (add T φ x)).Finite ↔
      ∃ L : Multiset ℂ, (0:ℂ) ∉ L ∧ realizes (add T φ x) L := by
  rw [finite_spectrum h]
  constructor
  · intro hf
    obtain ⟨y,hy⟩ := finite_center h φ x hf
    obtain ⟨p,hp,_⟩ := exists_poly h hy
    have h0 : p.eval 0 = 1 := by simpa only [det_zero,one_mul] using (hp.2 0).symm
    refine ⟨p.roots.map Inv.inv,?_,list_from h hp ?_⟩
    · simp [mem_roots (norm_ne h0),IsRoot.def,h0]
    intro b _
    simpa only [inv_inv,count_roots] using (count_inv p.roots b⁻¹).symm
  rintro ⟨L,_,hr⟩
  apply L.toFinset.finite_toSet.subset
  intro b hb
  exact Multiset.mem_toFinset.mpr (((hr b hb.1).2.1).mp hb)

theorem at_center (h : Quasi T) (hin : Function.Injective T)
    (hy : Quasi (add T φ y)) (hL : (0:ℂ) ∉ L) :
    (∃! x : H, over T φ x y ∧ realizes (add T φ x) L) ↔ room (add T φ y) L.card := by
  simp_rw [← index_iff h hL]
  rw [assignment h hin hy,index_zero,index_degree L hL,and_iff_right rfl]

theorem level_count (h : Quasi T) (hin : Function.Injective T) (ho : over T φ x y)
    (hL : (0:ℂ) ∉ L) (hr : realizes (add T φ x) L) (n : ℕ) :
    atLevel T φ x y n ↔ L.card ≤ n := by
  have hp := (index_iff h hL).mpr ⟨ho,hr⟩
  rw [assigned.degree h hin hp,index_degree L hL]

end MathLab.Pole
