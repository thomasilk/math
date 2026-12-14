import Questions
import MathLab.SignedPeaks
import MathLab.BiasArc

namespace Proof
open MathLab.Sampling Filter

theorem blocks : Questions.Blocks := by
  intro F g c b k U hc hF hb hU
  exact signed_blocks hc hF hb k hU

theorem certify : Questions.Certify := by
  intro r F α δ a b l u A B hα hδ
  exact certify_arcs hα hδ l u A B

theorem signs : Questions.Signs := by
  intro F g c b hc hF hlo hhi hb hbu
  exact signs_in_blocks hc hF (by norm_num : (1:ℝ) ≤ 10000)
    (by norm_num : (10000:ℝ)^2 ≤ 1000000000) hlo hhi hb hbu

theorem binary : Questions.Binary := by
  intro F g c hc hF hx
  exact signed_blocks hc hF (by norm_num : (1:ℝ) < 2) 19 (lt_mem_nhds hx)

end Proof

#print axioms Proof.blocks
#print axioms Proof.certify
#print axioms Proof.signs
#print axioms Proof.binary
