import MathLab.FrameAllocation

/-! The scalar model produces cyclic counterexamples with exactly the specified aspect ratio. -/
noncomputable section
namespace MathLab.Fill
open Real
namespace Stars.Two
open Filter Topology

variable {a c m w : ℝ} {p R q u : ℚ} {t : ℕ}

theorem rational_model (H : Model a c m p t w R q u) :
    hard a c m p t w := by
  obtain ⟨B,v,hcover,hmiss⟩ := avoid_large H.visible H.visible' H.cover
  obtain ⟨M,k,l,hM,hB,hk,hl⟩ := many_common H.visible H.hidden B
  have hk' : (k:ℝ) ≤ M := hk.le.trans (mul_le_of_le_one_left (Nat.cast_nonneg M) H.visible')
  have hl' : (l:ℝ) ≤ M := hl.le.trans (mul_le_of_le_one_left (Nat.cast_nonneg M) H.hidden')
  let e := p-(R*q+(1-R)*u)
  have he : (e:ℝ) = (p:ℝ)-((R:ℝ)*q+(1-(R:ℝ))*u) := by unfold e; push_cast; try rfl
  have hep : 0 ≤ (e:ℝ) := he.symm ▸ sub_nonneg.mpr H.cap
  obtain ⟨x,y,d,D,hD,hx,hy,hd⟩ := allocate H.block H.block' hep
    (by exact_mod_cast hk' : k ≤ M) (by exact_mod_cast hl' : l ≤ M)
  rw [he] at hd
  exact (H.convert hM hD hx hy hd hk hl hcover (hmiss M k hB hk)).realize

end Stars.Two

end MathLab.Fill
